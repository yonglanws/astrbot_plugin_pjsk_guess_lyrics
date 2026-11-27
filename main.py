from __future__ import annotations

import asyncio
import functools
import inspect
import json
import random
import threading
import time
import os
import sqlite3
import urllib.request
import urllib.error
import io
import re
import uuid
from datetime import datetime
from contextlib import aclosing, contextmanager
from dataclasses import dataclass
from pathlib import Path
from typing import Optional, List, Dict, Generator, Tuple
from collections import OrderedDict
from urllib.parse import quote

from PIL import Image, ImageDraw, ImageFont
from pilmoji import Pilmoji

try:
    import aiohttp
except ImportError:  # pragma: no cover - fallback when aiohttp unavailable
    aiohttp = None  # type: ignore[assignment]

from astrbot.api import logger

try:
    from astrbot.api.event import filter, AstrMessageEvent
    from astrbot.api.star import Context, Star, register, StarTools
    import astrbot.api.message_components as Comp
    from astrbot.core.utils.session_waiter import (
        session_waiter,
        SessionController,
        SessionFilter,
    )
    from astrbot.api import AstrBotConfig
    from astrbot.core.utils.astrbot_path import get_astrbot_data_path
except ImportError:
    logger.error("Failed to import from astrbot.api, attempting fallback.")
    from astrbot.core.plugin import Plugin as Star, Context, register, filter, AstrMessageEvent
    import astrbot.core.message_components as Comp
    from astrbot.core.utils.session_waiter import (
        session_waiter,
        SessionController,
        SessionFilter,
    )

    class StarTools:
        @staticmethod
        def get_data_dir(plugin_name: str) -> Path:
            return Path(__file__).parent.parent.parent.parent / 'data' / 'plugin_data' / plugin_name

    def get_astrbot_data_path() -> Path:
        return Path(__file__).parent.parent.parent.parent / 'data'


try:
    from .master_data_service import SERVER_JP, SERVER_SC, MasterDataService
except ImportError:  # 直接以脚本方式加载（单测）时使用绝对导入
    from master_data_service import SERVER_JP, SERVER_SC, MasterDataService

try:
    from .binding_adapter import BindingAdapter
except ImportError:  # 直接以脚本方式加载（单测）时使用绝对导入
    from binding_adapter import BindingAdapter



try:
    from PIL.Image import Resampling
    LANCZOS = Resampling.LANCZOS
except ImportError:
    LANCZOS = 1


PLUGIN_NAME = "pjsk_guess_lyrics"
PLUGIN_AUTHOR = "慵懒午睡"
PLUGIN_DESCRIPTION = "PJSK歌词猜曲插件"
PLUGIN_VERSION = "1.5.4"
PLUGIN_REPO_URL = "https://github.com/yonglanws/astrbot_plugin_pjsk_guess_lyrics"


def _atomic_write_text(path: Path, text: str) -> None:
    """进程/线程安全的原子写文本文件。"""
    tmp = path.with_name(
        f"{path.name}.{os.getpid()}.{threading.get_ident()}.{uuid.uuid4().hex[:8]}.tmp"
    )
    try:
        tmp.write_text(text, encoding="utf-8")
        tmp.replace(path)
    except Exception:
        try:
            tmp.unlink(missing_ok=True)
        except OSError:
            pass
        raise


def _text_needs_pilmoji(text: str) -> bool:
    """判断文本是否包含 Emoji / 非 BMP 字符，纯 ASCII/中日文直接走 PIL 渲染。"""
    for ch in text:
        cp = ord(ch)
        if cp > 0xFFFF or 0x2600 <= cp <= 0x27BF or cp in (0xFE0F, 0x200D, 0x20E3):
            return True
    return False


_PREFIX_CHARS = ("/", "／", "!", "！")


def _strip_optional_prefix(text: str) -> str:
    s = (text or "").strip()
    if s and s[0] in _PREFIX_CHARS:
        return s[1:].strip()
    return s


def _has_command_handler(event: AstrMessageEvent, text: str, is_bare_numeric: bool) -> bool:
    """检查事件是否命中其他插件的指令过滤器，避免 session_waiter 吞掉无关指令。"""
    getter = getattr(event, "get_extra", None)
    if not callable(getter):
        return False
    try:
        handlers = getter("activated_handlers") or ()
    except Exception:
        return False
    starts_with_prefix = bool(text) and text[0] in _PREFIX_CHARS
    for handler in handlers:
        filters = getattr(handler, "event_filters", None) or getattr(handler, "filters", None) or ()
        for flt in filters:
            fname = type(flt).__name__
            if fname in ("CommandFilter", "CommandGroupFilter"):
                return True
            if fname == "RegexFilter" and starts_with_prefix and not is_bare_numeric:
                return True
    return False


def _suppress_default_llm(event) -> None:
    """阻止本条消息继续触发 AstrBot 默认的 LLM（人格角色扮演）回复。

    只关闭默认 LLM 链路，不终止事件传播：娱乐插件之间存在同名指令别名
    （如“退出”“切换国服题库”），其他插件的处理器仍需收到同一条消息。
    """
    should_call_llm = getattr(event, "should_call_llm", None)
    if callable(should_call_llm):
        # AstrBot 的语义：传入 True 表示禁止默认 LLM 请求
        # （管线判断条件为 not event.call_llm）。
        should_call_llm(True)
    else:
        # 极老版本没有该 API，退回终止事件传播。
        event.stop_event()


def _command(*args, **kwargs):
    """注册指令处理器，并在调用时关闭默认 LLM 回复。

    指令消息已经由插件自己回复；若不禁用默认 LLM 链路，AstrBot 在
    @/唤醒消息上还会再走一遍人格对话，对同一条指令再回复一遍。
    """

    # 统一补齐带斜杠的别名，覆盖主命令和所有别名（含后续新增指令）。
    alias = kwargs.get("alias")
    aliases = {alias} if isinstance(alias, str) else set(alias or ())
    if args:
        primary = str(args[0])
        if primary and not primary.startswith("/"):
            aliases.add(f"/{primary}")
    for name in list(aliases):
        name = str(name)
        if name and not name.startswith("/"):
            aliases.add(f"/{name}")
    if aliases:
        kwargs["alias"] = aliases

    register_command = filter.command(*args, **kwargs)

    def decorator(func):
        if inspect.isasyncgenfunction(func):

            @functools.wraps(func)
            async def asyncgen_wrapper(self, event, *f_args, **f_kwargs):
                _suppress_default_llm(event)
                async with aclosing(func(self, event, *f_args, **f_kwargs)) as gen:
                    async for item in gen:
                        yield item

            return register_command(asyncgen_wrapper)

        @functools.wraps(func)
        async def coroutine_wrapper(self, event, *f_args, **f_kwargs):
            _suppress_default_llm(event)
            return await func(self, event, *f_args, **f_kwargs)

        return register_command(coroutine_wrapper)

    return decorator


DEFAULT_PLATFORM_NAME = "aiocqhttp"
OFFICIAL_PLATFORM_NAME = "qq_official"
# 中央绑定插件同时接受 WebSocket / Webhook 两种官方适配器；插件内部统一
# 归一到 qq_official，避免同一个人在两种接入方式下被拆成两份数据。
OFFICIAL_PLATFORM_NAMES = frozenset({OFFICIAL_PLATFORM_NAME, "qq_official_webhook"})
MAX_BINDINGS_PER_QQ = 2
OFFICIAL_QID_PATTERN = re.compile(r"^[0-9a-fA-F]{32}$")

# --- 题库服务器与官机 markdown 机制（与 PJSK Wordle 保持一致） ---
SERVER_JP = "jp"
SERVER_SC = "sc"
SERVER_LABELS = {SERVER_JP: "日服", SERVER_SC: "国服"}
SERVER_BADGES = {SERVER_JP: "日服题库", SERVER_SC: "国服题库"}
# 结算尾部显示的切换指令（当前日服 → 提示切换国服）
SWITCH_COMMANDS = {SERVER_JP: "歌词猜曲切换国服题库", SERVER_SC: "歌词猜曲切换日服题库"}
# 结算连接入口使用的指令名（与注册指令别名一一对应）
CONNECT_SWITCH_COMMANDS = {SERVER_JP: "歌词猜曲切换国服题库", SERVER_SC: "歌词猜曲切换日服题库"}

# 指令连接的默认 markdown 模板：QQ 官方机器人 markdown 消息的参数指令标签
# （见 bot.q.qq.com/wiki 的 markdown / text-chain 文档）。
# text 只放指令本身：QQ 客户端在群聊发送时会自动 @ 官方机器人，
# 拼进 "@id" 反而会出现双重 @。
DEFAULT_CONNECT_TEMPLATE = '<qqbot-cmd-input text="{encoded_command}" show="{encoded_name}" />'
DEFAULT_JP_RESOURCE_URL_BASE = "https://storage.exmeaning.com/sekai-jp-assets"
DEFAULT_SC_RESOURCE_URL_BASE = "https://storage.exmeaning.com/sekai-sc-assets"
# 旧版本默认模板特征：命中即视为未自定义，自动升级到新默认模板
_LEGACY_TEMPLATE_MARKERS = ("{encoded_at_text}", "mqqapi://")

# 快捷入口：所有 PJSK 娱乐插件的触发指令，Wordle 固定排最后



@dataclass
class SongInfo:
    """歌曲信息数据类"""
    music_id: int
    original_name: str
    lrc_path: Path
    image_path: Optional[Path] = None
    cn_title: Optional[str] = None
    
    @property
    def display_name(self) -> str:
        """获取显示名称"""
        return self.cn_title if self.cn_title else self.original_name


@dataclass
class GameData:
    """游戏数据类"""
    correct_song: SongInfo
    lyrics_snippet: List[str]
    options: List[SongInfo]
    correct_index: int
    score: int = 1


@dataclass
class GameSession:
    """游戏会话状态"""
    game_data: Optional[GameData] = None
    answer_index: Optional[int] = None
    game_ended_by_timeout: bool = False
    total_attempts: int = 0
    player_attempts: Dict[str, int] = None
    
    def __post_init__(self):
        if self.player_attempts is None:
            self.player_attempts = {}


class LRUDict(OrderedDict):
    """LRU缓存字典，防止内存无限增长"""
    
    def __init__(self, max_size: int = 500):
        super().__init__()
        self.max_size = max_size
    
    def __setitem__(self, key, value):
        if key in self:
            self.move_to_end(key)
        super().__setitem__(key, value)
        if len(self) > self.max_size:
            self.popitem(last=False)


class Config:
    """配置常量"""
    DEFAULT_OPTION_COUNT = 10
    DEFAULT_TIMEOUT = 30
    DEFAULT_COOLDOWN = 30
    DEFAULT_DAILY_LIMIT = 10
    DEFAULT_MAX_ATTEMPTS = 10
    CLEANUP_INTERVAL = 3600
    MAX_AGE_SECONDS = 3600
    LYRICS_LINES_COUNT = 20
    MAX_CUSTOM_NAME_LENGTH = 20
    MAX_SESSION_CACHE_SIZE = 500
    
    class Image:
        MAX_WIDTH = 800
        PADDING = 40
        LINE_SPACING = 15
        OPTION_HEIGHT = 80
        HEADER_HEIGHT = 60
        COVER_SIZE = 60
        
        class Grid:
            COLUMNS = 2
            CARD_WIDTH = 480
            CARD_HEIGHT = 160
            CARD_GAP = 20
            CARD_PADDING = 15
            COVER_SIZE = 130
        
        class FontSize:
            LYRICS_JP = 28
            LYRICS_CN = 24
            TITLE = 36
            OPTION = 24
            SMALL = 18
            CARD_TITLE = 24
            CARD_SUBTITLE = 16
    
    class Color:
        BG_WHITE = (255, 255, 255)
        BG_LIGHT = (248, 249, 250)
        BG_CARD = (255, 255, 255)
        TEXT_DARK = (33, 37, 41)
        TEXT_GRAY = (108, 117, 125)
        TEXT_LIGHT_GRAY = (173, 181, 189)
        TEXT_ACCENT = (102, 126, 234)
        TEXT_JP = (33, 37, 41)
        TEXT_CN = (108, 117, 125)
        BORDER_LIGHT = (222, 226, 230)
        CARD_SHADOW = (233, 236, 239)
        BG_DARK = (25, 25, 35)
        BG_MEDIUM = (30, 30, 50)
        BG_RANKING = (30, 40, 60)
        TEXT_WHITE = (255, 255, 255)
        TEXT_SHADOW = (100, 100, 120)
        TEXT_GOLD = (255, 220, 100)
        TEXT_YELLOW = (255, 200, 100)
        TEXT_GREEN = (100, 255, 100)
        TEXT_BLUE = (100, 200, 255)
        TEXT_SUBTITLE = (102, 102, 102)
        OUTLINE = (80, 80, 120)
        CARD_OUTLINE = (70, 72, 100)
        LINE = (60, 60, 80)
        MEDAL_GOLD = (255, 215, 0)


class CloudJacketLoader:
    """云端曲绘加载器（复用 aiohttp 连接池、原子落盘、有界 LRU 磁盘缓存）。"""

    MAX_FILE_SIZE = 10 * 1024 * 1024
    MAX_IMAGE_DIMENSION = 4096
    MAX_PIXELS = 50 * 1024 * 1024
    DEFAULT_MAX_CACHE_MB = 150
    PRUNE_TARGET_RATIO = 0.8
    PRUNE_INTERVAL_SECONDS = 60.0
    MTIME_TOUCH_INTERVAL_SECONDS = 3600.0

    def __init__(self, cache_dir: Optional[Path] = None, config=None):
        self.cache_dir = cache_dir
        self.config = config or {}
        self._session = None
        self._session_loop: Optional[asyncio.AbstractEventLoop] = None
        self._session_lock: Optional[asyncio.Lock] = None
        self._session_lock_loop: Optional[asyncio.AbstractEventLoop] = None
        self._prune_lock = threading.Lock()
        self._last_prune_ts: float = 0.0
        self.max_cache_bytes: Optional[int] = None
        if cache_dir:
            cache_dir.mkdir(parents=True, exist_ok=True)

    def _effective_max_cache_bytes(self) -> int:
        if self.max_cache_bytes is not None:
            return max(0, int(self.max_cache_bytes))
        raw = self.config.get("jacket_cache_max_mb", self.DEFAULT_MAX_CACHE_MB)
        try:
            mb = float(self.DEFAULT_MAX_CACHE_MB if raw is None or raw == "" else raw)
        except (TypeError, ValueError):
            mb = float(self.DEFAULT_MAX_CACHE_MB)
        if mb <= 0:
            return 0
        return int(mb * 1024 * 1024)

    def _get_session_lock(self) -> asyncio.Lock:
        loop = asyncio.get_running_loop()
        if self._session_lock is None or self._session_lock_loop is not loop:
            self._session_lock = asyncio.Lock()
            self._session_lock_loop = loop
        return self._session_lock

    async def _get_session(self):
        if aiohttp is None:
            return None
        loop = asyncio.get_running_loop()
        if (
            self._session is not None
            and not self._session.closed
            and self._session_loop is loop
        ):
            return self._session
        async with self._get_session_lock():
            if (
                self._session is not None
                and not self._session.closed
                and self._session_loop is loop
            ):
                return self._session
            if self._session is not None and not self._session.closed:
                if self._session_loop is loop:
                    try:
                        await self._session.close()
                    except Exception:
                        pass
            self._session = aiohttp.ClientSession(
                timeout=aiohttp.ClientTimeout(total=15, connect=5),
                headers={"User-Agent": "Mozilla/5.0"},
            )
            self._session_loop = loop
            return self._session

    async def close(self) -> None:
        """关闭复用的 aiohttp ClientSession。"""
        session = self._session
        session_loop = self._session_loop
        self._session = None
        self._session_loop = None
        if session is not None and not session.closed:
            try:
                cur_loop = asyncio.get_running_loop()
            except RuntimeError:
                cur_loop = None
            if session_loop is None or session_loop is cur_loop:
                try:
                    await session.close()
                except Exception as exc:
                    logger.warning(f"关闭曲绘下载会话失败: {exc}")

    terminate = close

    def _format_jacket_id(self, music_id: int) -> str:
        """格式化曲绘 ID：1-99 补零至三位，其余保持原样。"""
        return f"{music_id:03d}" if 1 <= music_id <= 99 else str(music_id)

    def get_jacket_url(self, music_id: int, server: str = SERVER_JP) -> Optional[str]:
        """获取当前题库服务器对应的曲绘 URL。"""
        if music_id < 1:
            return None
        config_key = "sc_resource_url_base" if server == SERVER_SC else "jp_resource_url_base"
        default = DEFAULT_SC_RESOURCE_URL_BASE if server == SERVER_SC else DEFAULT_JP_RESOURCE_URL_BASE
        base_url = str(self.config.get(config_key, default) or default).strip().rstrip("/")
        jacket_id = self._format_jacket_id(music_id)
        return f"{base_url}/music/jacket/jacket_s_{jacket_id}/jacket_s_{jacket_id}.png"

    def _cache_file_for(self, music_id: int, server: str = SERVER_JP) -> Optional[Path]:
        if not self.cache_dir:
            return None
        return self.cache_dir / f"{server}_{music_id}.png"

    @classmethod
    def _touch_mtime_throttled(cls, path: Path, st_mtime: float) -> None:
        now = time.time()
        if now - st_mtime > cls.MTIME_TOUCH_INTERVAL_SECONDS:
            try:
                os.utime(path, (now, now))
            except OSError:
                pass

    def prune_cache_sync(self, *, force: bool = False) -> int:
        """按最近使用时间 (mtime/atime) 淘汰超限曲绘缓存，直到降至上限 80%。"""
        if not self.cache_dir or not self.cache_dir.exists():
            return 0
        limit = self._effective_max_cache_bytes()
        if limit <= 0:
            return 0
        with self._prune_lock:
            now_mono = time.monotonic()
            if not force and (now_mono - self._last_prune_ts) < self.PRUNE_INTERVAL_SECONDS:
                return 0
            self._last_prune_ts = now_mono
            now = time.time()
            entries: list[tuple[float, int, Path]] = []
            total = 0
            try:
                for path in self.cache_dir.iterdir():
                    if not path.is_file():
                        continue
                    try:
                        st = path.stat()
                    except OSError:
                        continue
                    if ".tmp" in path.name:
                        if now - st.st_mtime > 600:
                            try:
                                path.unlink(missing_ok=True)
                            except OSError:
                                pass
                        continue
                    entries.append((max(st.st_mtime, st.st_atime), st.st_size, path))
                    total += st.st_size
            except OSError:
                return 0
            if total <= limit:
                return 0
            target = int(limit * self.PRUNE_TARGET_RATIO)
            entries.sort(key=lambda item: item[0])
            removed = 0
            for _, size, path in entries:
                if total <= target:
                    break
                try:
                    path.unlink(missing_ok=True)
                    total -= size
                    removed += 1
                except OSError:
                    continue
            if removed:
                logger.info(
                    f"[歌词猜曲] 曲绘缓存 LRU 清理完成，删除 {removed} 个文件，"
                    f"当前约 {total / 1024 / 1024:.1f} MB。"
                )
            return removed

    async def prune_cache(self, *, force: bool = False) -> int:
        """异步在工作线程执行曲绘缓存 LRU 清理。"""
        return await asyncio.to_thread(self.prune_cache_sync, force=force)

    @staticmethod
    def _atomic_save_png(img: Image.Image, target: Path, raw_png_bytes: Optional[bytes] = None) -> None:
        target.parent.mkdir(parents=True, exist_ok=True)
        tmp = target.with_name(
            f".{target.name}.{os.getpid()}.{threading.get_ident()}.{uuid.uuid4().hex[:8]}.tmp"
        )
        try:
            if raw_png_bytes:
                tmp.write_bytes(raw_png_bytes)
            else:
                img.save(tmp, format="PNG", optimize=True)
            os.replace(tmp, target)
        except Exception:
            try:
                tmp.unlink(missing_ok=True)
            except OSError:
                pass
            raise

    def _load_cached_image_sync(self, cache_file: Optional[Path]) -> Optional[Image.Image]:
        if not cache_file or not cache_file.exists():
            return None
        try:
            st = cache_file.stat()
            with Image.open(cache_file) as img:
                img.load()
                copy = img.copy()
            self._touch_mtime_throttled(cache_file, st.st_mtime)
            return copy
        except Exception as e:
            logger.warning(f"Failed to load cached image {cache_file}: {e}")
            try:
                cache_file.unlink(missing_ok=True)
            except OSError:
                pass
            return None

    def _check_cached_file_sync(self, cache_file: Optional[Path]) -> Optional[Path]:
        if not cache_file or not cache_file.is_file():
            return None
        try:
            st = cache_file.stat()
            if st.st_size > 0:
                self._touch_mtime_throttled(cache_file, st.st_mtime)
                return cache_file
        except OSError:
            pass
        return None

    def _decode_and_cache_sync(
        self,
        img_data: bytes,
        music_id: int,
        cache_file: Optional[Path],
    ) -> Optional[Image.Image]:
        with Image.open(io.BytesIO(img_data)) as opened:
            width, height = opened.size
            if width > self.MAX_IMAGE_DIMENSION or height > self.MAX_IMAGE_DIMENSION:
                logger.warning(
                    f"Image dimensions too large for music_id {music_id}: {width}x{height}"
                )
                return None
            if width * height > self.MAX_PIXELS:
                logger.warning(
                    f"Image pixel count too large for music_id {music_id}: {width * height}"
                )
                return None
            is_png = (opened.format or "").upper() == "PNG"
            opened.load()
            result = opened.copy()

        if cache_file:
            try:
                self._atomic_save_png(result, cache_file, raw_png_bytes=img_data if is_png else None)
                self.prune_cache_sync(force=False)
            except Exception as save_error:
                logger.warning(f"Failed to cache jacket image: {save_error}")
        return result

    def _download_bytes_sync(self, url: str, music_id: int) -> Optional[bytes]:
        req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
        with urllib.request.urlopen(req, timeout=10) as response:
            content_length = response.headers.get("Content-Length") if response.headers else None
            if content_length:
                try:
                    if int(content_length) > self.MAX_FILE_SIZE:
                        logger.warning(f"Image Content-Length too large for music_id {music_id}: {content_length}")
                        return None
                except ValueError:
                    pass
            chunks: list[bytes] = []
            total = 0
            while True:
                chunk = response.read(8192)
                if not chunk:
                    break
                total += len(chunk)
                if total > self.MAX_FILE_SIZE:
                    logger.warning(f"Image file too large for music_id {music_id}: {total} bytes")
                    return None
                chunks.append(chunk)
            return b"".join(chunks)

    async def _download_bytes_async(self, url: str, music_id: int) -> Optional[bytes]:
        session = await self._get_session()
        if session is None:
            return await asyncio.to_thread(self._download_bytes_sync, url, music_id)
        async with session.get(url) as response:
            if response.status != 200:
                logger.warning(
                    f"Failed to download jacket for music_id {music_id}: HTTP {response.status}"
                )
                return None
            content_length = response.headers.get("Content-Length")
            if content_length:
                try:
                    if int(content_length) > self.MAX_FILE_SIZE:
                        logger.warning(
                            f"Image Content-Length too large for music_id {music_id}: {content_length}"
                        )
                        return None
                except ValueError:
                    pass
            buf = bytearray()
            async for chunk in response.content.iter_chunked(8192):
                buf.extend(chunk)
                if len(buf) > self.MAX_FILE_SIZE:
                    logger.warning(
                        f"Image file too large for music_id {music_id}: {len(buf)} bytes"
                    )
                    return None
            return bytes(buf)

    def load_jacket_image(self, music_id: int, server: str = SERVER_JP) -> Optional[Image.Image]:
        """同步加载曲绘图片（保留向后兼容；异步路径请调用 load_jacket_image_async）。"""
        cache_file = self._cache_file_for(music_id, server)
        cached = self._load_cached_image_sync(cache_file)
        if cached is not None:
            return cached

        url = self.get_jacket_url(music_id, server)
        if not url:
            return None

        try:
            img_data = self._download_bytes_sync(url, music_id)
            if not img_data:
                return None
            return self._decode_and_cache_sync(img_data, music_id, cache_file)
        except Exception as e:
            logger.warning(f"Failed to load jacket from cloud for music_id {music_id}: {e}")
            return None

    def ensure_jacket_cached(self, music_id: int, server: str = SERVER_JP) -> Optional[Path]:
        """同步确保曲绘已缓存为有效本地 PNG 文件并返回其路径。"""
        cache_file = self._cache_file_for(music_id, server)
        existing = self._check_cached_file_sync(cache_file)
        if existing is not None:
            return existing
        img = self.load_jacket_image(music_id, server)
        if img is None:
            return None
        try:
            if cache_file and cache_file.is_file():
                return cache_file
        finally:
            img.close()
        return None

    async def load_jacket_image_async(
        self, music_id: int, server: str = SERVER_JP
    ) -> Optional[Image.Image]:
        """异步复用 aiohttp 连接池加载曲绘，并在工作线程解码与原子缓存。"""
        cache_file = self._cache_file_for(music_id, server)
        cached = await asyncio.to_thread(self._load_cached_image_sync, cache_file)
        if cached is not None:
            return cached

        url = self.get_jacket_url(music_id, server)
        if not url:
            return None

        try:
            img_data = await self._download_bytes_async(url, music_id)
            if not img_data:
                return None
            return await asyncio.to_thread(
                self._decode_and_cache_sync, img_data, music_id, cache_file
            )
        except asyncio.CancelledError:
            raise
        except Exception as e:
            logger.warning(f"Failed to load jacket from cloud for music_id {music_id}: {e}")
            return None

    async def ensure_jacket_cached_async(
        self, music_id: int, server: str = SERVER_JP
    ) -> Optional[Path]:
        """异步复用 aiohttp 连接池确保曲绘已落盘缓存并返回路径。"""
        cache_file = self._cache_file_for(music_id, server)
        existing = await asyncio.to_thread(self._check_cached_file_sync, cache_file)
        if existing is not None:
            return existing
        img = await self.load_jacket_image_async(music_id, server)
        if img is None:
            return None
        try:
            if cache_file and await asyncio.to_thread(cache_file.is_file):
                return cache_file
        finally:
            img.close()
        return None


class LocalDataManager:
    """本地数据管理器，从本地文件读取歌曲翻译和别名数据"""
    
    def __init__(self, data_dir: Path, songs_file: Optional[Path] = None, aliases_file: Optional[Path] = None):
        self.data_dir = data_dir
        self.data_dir.mkdir(parents=True, exist_ok=True)
        self.songs_file = songs_file
        self.aliases_file = aliases_file
        self.cn_map: Dict[int, str] = {}
        self.name_to_id_map: Dict[str, int] = {}
        self.id_to_name_map: Dict[int, str] = {}
        self.aliases_map: Dict[int, List[str]] = {}
        self._load_local_data()
    
    def _load_local_data(self):
        """从本地 JSON 文件加载数据"""
        self._load_songs_data()
        self._load_aliases_data()
    
    def _load_songs_data(self):
        """加载歌曲数据（包含中文翻译）"""
        if self.songs_file and self.songs_file.exists():
            self._parse_songs_file(self.songs_file)
        else:
            translation_file = self.data_dir / "translations.json"
            if translation_file.exists():
                try:
                    with open(translation_file, 'r', encoding='utf-8') as f:
                        data = json.load(f)
                        self._build_cn_map(data)
                    logger.info(f"Loaded {len(self.cn_map)} translations from local file")
                except (json.JSONDecodeError, IOError, OSError) as e:
                    logger.warning(f"Failed to load translations: {e}")
            else:
                logger.warning(f"Translation file not found: {translation_file}")
    
    def _parse_songs_file(self, file_path: Path):
        """解析 songs.json 格式的数据"""
        try:
            with open(file_path, 'r', encoding='utf-8') as f:
                data = json.load(f)

            for item in data:
                if item.get("g") == "music":
                    music_id = item.get("id")
                    name = item.get("n", "")
                    cn_title = item.get("cn")
                    
                    if music_id:
                        self.id_to_name_map[music_id] = name
                        if cn_title:
                            self.cn_map[music_id] = cn_title
                            self.name_to_id_map[cn_title] = music_id
                        self.name_to_id_map[name] = music_id

            logger.info(f"Loaded {len(self.cn_map)} translations, {len(self.id_to_name_map)} songs from songs.json")
        except (json.JSONDecodeError, IOError, OSError, KeyError) as e:
            logger.warning(f"Failed to load songs data: {e}")
    
    def _build_cn_map(self, search_index_data: List[Dict]):
        """构建 musicId -> 中文标题 的映射"""
        self.cn_map = {}
        for item in search_index_data:
            if item.get("g") == "music" and item.get("cn"):
                try:
                    music_id = int(item.get("id"))
                    self.cn_map[music_id] = item["cn"]
                except (ValueError, TypeError):
                    continue
    
    def _load_aliases_data(self):
        """加载别名数据"""
        if self.aliases_file and self.aliases_file.exists():
            self._parse_aliases_file(self.aliases_file)
        else:
            aliases_file = self.data_dir / "aliases.json"
            if aliases_file.exists():
                try:
                    with open(aliases_file, 'r', encoding='utf-8') as f:
                        data = json.load(f)
                        self._build_aliases_map(data)
                    logger.info(f"Loaded {len(self.aliases_map)} aliases from local file")
                except (json.JSONDecodeError, IOError, OSError) as e:
                    logger.warning(f"Failed to load aliases: {e}")
    
    def _parse_aliases_file(self, file_path: Path):
        """解析 aliases.json 格式的数据"""
        try:
            with open(file_path, 'r', encoding='utf-8') as f:
                data = json.load(f)
            self._build_aliases_map(data)
            logger.info(f"Loaded {len(self.aliases_map)} aliases from aliases.json")
        except (json.JSONDecodeError, IOError, OSError) as e:
            logger.warning(f"Failed to load aliases data: {e}")
    
    def _build_aliases_map(self, aliases_data: Dict):
        """构建 musicId -> 别名列表 的映射"""
        self.aliases_map = {}
        musics = aliases_data.get("musics", [])
        for entry in musics:
            try:
                music_id = int(entry.get("music_id"))
                aliases = entry.get("aliases", [])
                if aliases:
                    self.aliases_map[music_id] = aliases
            except (ValueError, TypeError):
                continue
    
    def get_cn_title(self, music_id: Optional[int]) -> Optional[str]:
        """获取中文标题"""
        if music_id is None:
            return None
        return self.cn_map.get(music_id)
    
    def get_music_id_by_name(self, name: str) -> Optional[int]:
        """通过名称获取 music_id"""
        return self.name_to_id_map.get(name)
    
    def get_aliases(self, music_id: int) -> List[str]:
        """获取歌曲的所有别名"""
        return self.aliases_map.get(music_id, [])

    def apply_master_songs(self, songs: List[dict], replace: bool = False) -> None:
        """用 master 同步数据重建歌名/翻译/别名映射（覆盖两服并集）。"""
        if replace:
            self.cn_map.clear()
            self.name_to_id_map.clear()
            self.id_to_name_map.clear()
            self.aliases_map.clear()
        for song in songs:
            mid = song.get("id")
            title = song.get("title")
            if mid is None or not title:
                continue
            self.id_to_name_map[mid] = title
            self.name_to_id_map[title] = mid
            cn = song.get("cn")
            if cn:
                self.cn_map[mid] = cn
                self.name_to_id_map[cn] = mid
            aliases = song.get("aliases") or []
            if aliases:
                self.aliases_map[mid] = list(aliases)
    
    def reload_data(self):
        """重新加载本地数据"""
        self.cn_map.clear()
        self.name_to_id_map.clear()
        self.id_to_name_map.clear()
        self.aliases_map.clear()
        self._load_local_data()


class LrcParser:
    """LRC 歌词解析器"""
    
    ENCODINGS = ['utf-8', 'utf-8-sig', 'utf-16', 'shift-jis', 'gbk', 'latin1']

    # 开头的制作名单（作词/作曲/Lyrics/Composer…），不属于歌词，保留会破坏原文/译文的成对顺序
    _CREDIT_LINE = re.compile(
        r"^\s*(作词|作詞|作曲|编曲|編曲|制作人|制作|混音|翻译|翻譯|调教|調教|"
        r"lyrics?|music|composer|arranger|arrangement|vocal|artist|producer|"
        r"illustrator|movie|mixing)\s*[:：]",
        re.IGNORECASE,
    )
    # 行首 LRC 时间戳（如 [03:01.66] / [00:00.00-1] / 连续多时间戳），剥离而非整行丢弃
    _TIMESTAMP_PREFIX = re.compile(
        r"^(?:\[\d{1,2}:\d{2}(?:[.:]\d{1,3}(?:-\d+)?)?\])+\s*"
    )
    # 纯 LRC 元信息标记行（[ti:...] / [by:...] / [翻译：...] / [来自本家] / 异常负时间戳 [0-1:...]）
    _META_TAG_LINE = re.compile(
        r"^\[(?:ti|ar|al|by|offset|re|ve|length|翻译|翻譯|来自|來自|来源|來源|0-\d+:[^\]]*)[^\]]*\]$",
        re.IGNORECASE,
    )
    
    @classmethod
    def parse(cls, lrc_path: Path) -> List[str]:
        """解析 LRC 文件并提取歌词文本"""
        content = cls._read_file(lrc_path)
        if content is None:
            logger.error(f"Failed to read LRC file with any encoding: {lrc_path}")
            return []

        return cls._extract_lyrics(content)
    
    @classmethod
    def _read_file(cls, lrc_path: Path) -> Optional[str]:
        """尝试多种编码读取文件"""
        for encoding in cls.ENCODINGS:
            try:
                with open(lrc_path, 'r', encoding=encoding) as f:
                    return f.read()
            except (UnicodeDecodeError, LookupError, IOError):
                continue
        return None
    
    @classmethod
    def _extract_lyrics(cls, content: str) -> List[str]:
        """从内容中提取歌词（剥离时间戳、跳过元信息标记行与开头段的制作名单，保留方括号歌词）。"""
        lyrics = []
        leading = True
        for raw_line in content.split('\n'):
            line = raw_line.strip()
            if not line:
                continue
            line = cls._TIMESTAMP_PREFIX.sub("", line).strip()
            if not line or cls._META_TAG_LINE.match(line):
                continue
            if leading and cls._CREDIT_LINE.match(line):
                # 只跳过开头连续的名单；中间出现的同名行保留，避免打乱成对顺序
                continue
            leading = False
            lyrics.append(line)
        return lyrics


class LocalSongManager:
    """本地歌曲管理器"""
    
    def __init__(self, lyrics_dir: Path, data_manager: LocalDataManager, cloud_jacket_loader: Optional[CloudJacketLoader] = None):
        self.lyrics_dir = lyrics_dir
        self.data_manager = data_manager
        self.cloud_jacket_loader = cloud_jacket_loader
        self.songs: List[SongInfo] = []
        self._load_local_songs()
    
    def _load_local_songs(self):
        """加载所有歌曲"""
        if not self.lyrics_dir.exists():
            logger.warning(f"Lyrics directory does not exist: {self.lyrics_dir}")
            return
        
        lrc_files = list(self.lyrics_dir.glob("*.lrc"))
        
        for lrc_file in lrc_files:
            try:
                music_id = int(lrc_file.stem)
            except ValueError:
                logger.warning(f"Invalid lrc filename (not a number): {lrc_file}")
                continue
            
            original_name = self.data_manager.id_to_name_map.get(music_id, str(music_id))
            cn_title = self.data_manager.get_cn_title(music_id)
            
            self.songs.append(SongInfo(
                music_id=music_id,
                original_name=original_name,
                lrc_path=lrc_file,
                image_path=None,
                cn_title=cn_title
            ))
        
        logger.info(f"Loaded {len(self.songs)} songs from {self.lyrics_dir}")
    
    def get_random_song(self, songs: Optional[List[SongInfo]] = None) -> Optional[SongInfo]:
        """获取随机歌曲（默认从全部歌曲中选取，可指定题库曲池）"""
        pool = songs if songs is not None else self.songs
        return random.choice(pool) if pool else None

    def get_random_options(
        self,
        correct_song: SongInfo,
        option_count: int = Config.DEFAULT_OPTION_COUNT,
        songs: Optional[List[SongInfo]] = None,
    ) -> List[SongInfo]:
        """获取随机选项（包含正确答案，默认从全部歌曲中选取）"""
        pool = songs if songs is not None else self.songs
        options = [correct_song]
        available_songs = [s for s in pool if s.music_id != correct_song.music_id]
        
        if len(available_songs) >= option_count - 1:
            options.extend(random.sample(available_songs, option_count - 1))
        else:
            options.extend(available_songs)
        
        random.shuffle(options)
        return options
    
    def get_display_name(self, song: SongInfo) -> str:
        """获取歌曲显示名称"""
        return song.display_name
    
    def get_jacket_image(self, song: SongInfo, server: str = SERVER_JP) -> Optional[Image.Image]:
        """按当前题库服务器获取曲绘图片（优先从云端加载）。"""
        if self.cloud_jacket_loader:
            img = self.cloud_jacket_loader.load_jacket_image(song.music_id, server)
            if img:
                return img
        return None

    def ensure_jacket_cached(self, song: SongInfo, server: str = SERVER_JP) -> Optional[Path]:
        """按当前题库服务器获取曲绘缓存路径。"""
        if self.cloud_jacket_loader:
            return self.cloud_jacket_loader.ensure_jacket_cached(song.music_id, server)
        return None

    async def ensure_jacket_cached_async(
        self, song: SongInfo, server: str = SERVER_JP
    ) -> Optional[Path]:
        """异步按当前题库服务器获取曲绘缓存路径（复用 aiohttp 连接池）。"""
        if self.cloud_jacket_loader:
            return await self.cloud_jacket_loader.ensure_jacket_cached_async(
                song.music_id, server
            )
        return None


class ImageGenerator:
    """图片生成器"""

    PILMOJI_COOLDOWN_SECONDS = 120.0

    def __init__(self, font_path: Optional[Path] = None):
        self.font_path = font_path
        self._font_cache: OrderedDict[tuple[str, int], ImageFont.FreeTypeFont] = OrderedDict()
        self._font_cache_max = 16
        self._font_lock = threading.Lock()
        self._pilmoji_lock = threading.Lock()
        self._pilmoji_cooldown_until: float = 0.0

    def _get_font(self, size: int) -> ImageFont.FreeTypeFont:
        """线程安全地按需懒加载并按字号去重字体，避免启动时重复 mmap .ttf。"""
        key = (str(self.font_path or ""), int(size))
        with self._font_lock:
            cached = self._font_cache.get(key)
            if cached is not None:
                self._font_cache.move_to_end(key)
                return cached
        font = None
        if self.font_path and self.font_path.exists():
            try:
                font = ImageFont.truetype(str(self.font_path), int(size))
            except (IOError, OSError) as e:
                logger.error(f"Failed to load fonts: {e}")
        if font is None:
            font = ImageFont.load_default()
        with self._font_lock:
            self._font_cache[key] = font
            self._font_cache.move_to_end(key)
            while len(self._font_cache) > self._font_cache_max:
                self._font_cache.popitem(last=False)
            return font

    def clear_fonts(self) -> None:
        with self._font_lock:
            self._font_cache.clear()

    def _is_pilmoji_available(self) -> bool:
        with self._pilmoji_lock:
            return time.monotonic() >= self._pilmoji_cooldown_until

    def _trip_pilmoji_breaker(self, err: Exception) -> None:
        with self._pilmoji_lock:
            now = time.monotonic()
            was_open = now < self._pilmoji_cooldown_until
            self._pilmoji_cooldown_until = now + self.PILMOJI_COOLDOWN_SECONDS
        if not was_open:
            logger.warning(
                f"Pilmoji 远端表情渲染失败，已降级为 PIL 文本渲染并熔断 {int(self.PILMOJI_COOLDOWN_SECONDS)}s: {err}"
            )

    def _draw_safe_text(
        self,
        img: Image.Image,
        draw: ImageDraw.ImageDraw,
        pilmoji_ctx,
        xy: Tuple[int, int],
        text: str,
        *,
        font: ImageFont.FreeTypeFont,
        fill,
        anchor: Optional[str] = None,
        emoji_position_offset: Tuple[int, int] = (0, 0),
    ) -> None:
        """纯文本直接走 PIL 绘制；含 Emoji 时走 Pilmoji 并在网络/SSL 异常时自动降级并熔断。"""
        safe_text = str(text or "")
        if pilmoji_ctx is not None and _text_needs_pilmoji(safe_text) and self._is_pilmoji_available():
            try:
                kwargs = {"font": font, "fill": fill, "emoji_position_offset": emoji_position_offset}
                if anchor is not None:
                    kwargs["anchor"] = anchor
                pilmoji_ctx.text(xy, safe_text, **kwargs)
                return
            except Exception as err:
                self._trip_pilmoji_breaker(err)
        pil_kwargs = {"font": font, "fill": fill}
        if anchor is not None:
            pil_kwargs["anchor"] = anchor
        try:
            draw.text(xy, safe_text, **pil_kwargs)
        except ValueError:
            # 某些默认位图字体不支持 anchor 参数时回退无 anchor 绘制
            draw.text(xy, safe_text, font=font, fill=fill)

    def _measure_safe_text(
        self,
        draw: ImageDraw.ImageDraw,
        text: str,
        font: ImageFont.FreeTypeFont,
    ) -> Tuple[int, int]:
        safe_text = str(text or "")
        if not safe_text:
            return 0, 0
        try:
            bbox = draw.textbbox((0, 0), safe_text, font=font)
            return int(bbox[2] - bbox[0]), int(bbox[3] - bbox[1])
        except Exception:
            try:
                bbox = font.getbbox(safe_text)
                return int(bbox[2] - bbox[0]), int(bbox[3] - bbox[1])
            except Exception:
                return len(safe_text) * 16, 20

    @property
    def lyrics_jp_font(self):
        return self._get_font(Config.Image.FontSize.LYRICS_JP)

    @property
    def lyrics_cn_font(self):
        return self._get_font(Config.Image.FontSize.LYRICS_CN)

    @property
    def title_font(self):
        return self._get_font(Config.Image.FontSize.TITLE)

    @property
    def option_font(self):
        return self._get_font(Config.Image.FontSize.OPTION)

    @property
    def small_font(self):
        return self._get_font(Config.Image.FontSize.SMALL)

    @property
    def card_title_font(self):
        return self._get_font(Config.Image.FontSize.CARD_TITLE)

    @property
    def card_subtitle_font(self):
        return self._get_font(Config.Image.FontSize.CARD_SUBTITLE)

    @property
    def ranking_title_font(self):
        return self._get_font(48)

    @property
    def header_font(self):
        return self._get_font(28)

    @property
    def body_font(self):
        return self._get_font(26)

    @property
    def id_font(self):
        return self._get_font(16)

    @property
    def medal_font(self):
        return self._get_font(36)
    
    def _get_text_width(self, draw: ImageDraw.ImageDraw, text: str, font: ImageFont.FreeTypeFont) -> int:
        """获取文本宽度（多行文本按最宽一行计算）"""
        if not text:
            return 0
        try:
            return int(draw.textlength(text, font=font))
        except AttributeError:
            return font.getsize(text)[0]
        except ValueError:
            # PIL 无法直接测量多行文本（生产报 "can't measure length of multiline text"），
            # 退化成按最长一行计算，避免整张选项图失败
            return max(
                (int(draw.textlength(line, font=font)) for line in text.splitlines()),
                default=0,
            )

    def _truncate_text(self, draw: ImageDraw.ImageDraw, text: str, font: ImageFont.FreeTypeFont, max_width: int) -> str:
        """截断文本以适应最大宽度（顺带把换行/连续空白压成单空格，超长时补省略号）。"""
        text = " ".join(str(text or "").split())
        if not text or self._get_text_width(draw, text, font) <= max_width:
            return text
        ellipsis = "..."
        while text and self._get_text_width(draw, text + ellipsis, font) > max_width:
            text = text[:-1]
        return (text + ellipsis) if text else ellipsis

    def _wrap_line(self, draw: ImageDraw.ImageDraw, text: str, font: ImageFont.FreeTypeFont, max_width: int) -> List[str]:
        """按像素宽度折行，避免长歌词左右被裁切。"""
        clean = " ".join(str(text or "").split())
        if not clean:
            return []
        if self._get_text_width(draw, clean, font) <= max_width:
            return [clean]
        wrapped: List[str] = []
        current = ""
        for ch in clean:
            candidate = current + ch
            if current and self._get_text_width(draw, candidate, font) > max_width:
                wrapped.append(current)
                current = ch
            else:
                current = candidate
        if current:
            wrapped.append(current)
        return wrapped
    
    @staticmethod
    def _lyrics_pairs(lyrics_lines: List[str]) -> List[Tuple[str, str]]:
        """将资源中交替排列的原文与中文译文分组。"""
        return [
            (lyrics_lines[index], lyrics_lines[index + 1] if index + 1 < len(lyrics_lines) else "")
            for index in range(0, len(lyrics_lines), 2)
        ]

    def create_lyrics_image(self, lyrics_lines: List[str]) -> Optional[Image.Image]:
        """创建歌词图片（白色色调，原文与中文译文交替显示）"""
        dummy_img = None
        try:
            lyric_pairs = self._lyrics_pairs(lyrics_lines)
            if not lyric_pairs:
                return None

            colors = Config.Color
            padding = 50
            line_spacing = 10
            jp_cn_gap = 4
            sub_line_gap = 4
            max_content_width = Config.Image.MAX_WIDTH - padding * 2

            dummy_img = Image.new('RGB', (1, 1))
            dummy_draw = ImageDraw.Draw(dummy_img)
            wrapped_pairs: List[Tuple[List[str], List[str]]] = []
            max_text_width = 0
            for original, translation in lyric_pairs:
                jp_lines = self._wrap_line(dummy_draw, original, self.lyrics_jp_font, max_content_width)
                cn_lines = self._wrap_line(dummy_draw, translation, self.lyrics_cn_font, max_content_width) if translation else []
                wrapped_pairs.append((jp_lines, cn_lines))
                for line in jp_lines:
                    max_text_width = max(max_text_width, self._get_text_width(dummy_draw, line, self.lyrics_jp_font))
                for line in cn_lines:
                    max_text_width = max(max_text_width, self._get_text_width(dummy_draw, line, self.lyrics_cn_font))

            img_width = max(360, min(Config.Image.MAX_WIDTH, max_text_width + padding * 2))
            jp_height = Config.Image.FontSize.LYRICS_JP
            cn_height = Config.Image.FontSize.LYRICS_CN

            total_content_height = 0
            for jp_lines, cn_lines in wrapped_pairs:
                if jp_lines:
                    total_content_height += len(jp_lines) * jp_height + max(0, len(jp_lines) - 1) * sub_line_gap
                if cn_lines:
                    total_content_height += jp_cn_gap + len(cn_lines) * cn_height + max(0, len(cn_lines) - 1) * sub_line_gap
                total_content_height += line_spacing
            img_height = total_content_height + padding * 2 + 80

            img = Image.new('RGB', (img_width, img_height), colors.BG_WHITE)
            draw = ImageDraw.Draw(img)
            title = "歌词片段"
            title_width = self._get_text_width(draw, title, self.title_font)
            draw.text((max(padding, (img_width - title_width) // 2), 20), title, font=self.title_font, fill=colors.TEXT_ACCENT)

            y = padding + 60
            for jp_lines, cn_lines in wrapped_pairs:
                for idx_j, original in enumerate(jp_lines):
                    original_width = self._get_text_width(draw, original, self.lyrics_jp_font)
                    draw.text(
                        (max(padding, (img_width - original_width) // 2), y),
                        original,
                        font=self.lyrics_jp_font,
                        fill=colors.TEXT_JP,
                    )
                    y += jp_height + (sub_line_gap if idx_j < len(jp_lines) - 1 else 0)
                if cn_lines:
                    y += jp_cn_gap
                    for idx_c, translation in enumerate(cn_lines):
                        translation_width = self._get_text_width(draw, translation, self.lyrics_cn_font)
                        draw.text(
                            (max(padding, (img_width - translation_width) // 2), y),
                            translation,
                            font=self.lyrics_cn_font,
                            fill=colors.TEXT_GRAY,
                        )
                        y += cn_height + (sub_line_gap if idx_c < len(cn_lines) - 1 else 0)
                y += line_spacing
            return img
        except (IOError, OSError, ValueError, KeyError) as e:
            logger.error(f"Failed to create lyrics image: {e}")
            return None
        finally:
            if dummy_img is not None:
                dummy_img.close()
    

    
    def create_options_image(self, options: List[Tuple[int, Optional[str], str, Optional[str]]]) -> Optional[Image.Image]:
        """
        创建选项图片（两排网格布局，白色色调，大封面）
        
        Args:
            options: 选项列表，每个元素为 (序号, 中文名称, 原名称, 封面路径)
                     中文名称可能为 None
        
        Returns:
            生成的图片或 None
        """
        try:
            grid = Config.Image.Grid
            colors = Config.Color
            
            columns = grid.COLUMNS
            rows = (len(options) + columns - 1) // columns
            
            img_width = columns * grid.CARD_WIDTH + (columns + 1) * grid.CARD_GAP
            img_height = 80 + rows * grid.CARD_HEIGHT + (rows + 1) * grid.CARD_GAP
            
            img = Image.new('RGB', (img_width, img_height), colors.BG_LIGHT)
            draw = ImageDraw.Draw(img)
            
            option_total = max(1, len(options))
            header_text = f"请发送正确答案 (1-{option_total})"
            header_width = self._get_text_width(draw, header_text, self.title_font)
            draw.text(((img_width - header_width) // 2, 20), header_text, font=self.title_font, fill=colors.TEXT_ACCENT)
            
            for i, (num, cn_title, original_name, cover_path) in enumerate(options):
                row = i // columns
                col = i % columns
                
                x = grid.CARD_GAP + col * (grid.CARD_WIDTH + grid.CARD_GAP)
                y = 80 + grid.CARD_GAP + row * (grid.CARD_HEIGHT + grid.CARD_GAP)
                
                self._draw_option_card(img, draw, x, y, num, cn_title, original_name, cover_path)
            
            return img
        except (IOError, OSError, ValueError, KeyError) as e:
            logger.error(f"Failed to create options image: {e}")
            return None
    
    def _draw_option_card(
        self, 
        img: Image.Image, 
        draw: ImageDraw.ImageDraw, 
        x: int, 
        y: int, 
        num: int, 
        cn_title: Optional[str], 
        original_name: str,
        cover_path: Optional[str]
    ):
        """绘制单个选项卡片（白色色调，大封面）"""
        grid = Config.Image.Grid
        colors = Config.Color
        
        draw.rounded_rectangle(
            [x, y, x + grid.CARD_WIDTH, y + grid.CARD_HEIGHT],
            radius=15,
            fill=colors.BG_CARD,
            outline=colors.BORDER_LIGHT,
            width=1
        )
        
        if cover_path:
            self._paste_cover_in_card(img, cover_path, x, y, grid)
        
        text_start_x = x + grid.CARD_PADDING
        max_text_width = grid.CARD_WIDTH - grid.COVER_SIZE - grid.CARD_PADDING * 3
        
        num_text = f"{num}."
        num_offset = max(35, self._get_text_width(draw, num_text, self.card_title_font) + 8)
        title_max_width = max(40, max_text_width - num_offset)
        draw.text((text_start_x, y + grid.CARD_PADDING), num_text, font=self.card_title_font, fill=colors.TEXT_ACCENT)
        
        if cn_title:
            title = self._truncate_text(draw, cn_title, self.card_title_font, title_max_width)
            draw.text((text_start_x + num_offset, y + grid.CARD_PADDING), title, font=self.card_title_font, fill=colors.TEXT_DARK)
            
            subtitle = self._truncate_text(draw, original_name, self.card_subtitle_font, max_text_width)
            draw.text((text_start_x, y + grid.CARD_PADDING + 35), subtitle, font=self.card_subtitle_font, fill=colors.TEXT_GRAY)
        else:
            title = self._truncate_text(draw, original_name, self.card_title_font, title_max_width)
            draw.text((text_start_x + num_offset, y + grid.CARD_PADDING), title, font=self.card_title_font, fill=colors.TEXT_DARK)
            
            subtitle = self._truncate_text(draw, original_name, self.card_subtitle_font, max_text_width)
            draw.text((text_start_x, y + grid.CARD_PADDING + 35), subtitle, font=self.card_subtitle_font, fill=colors.TEXT_LIGHT_GRAY)
    
    def _paste_cover_in_card(self, img: Image.Image, cover_path: str, card_x: int, card_y: int, grid):
        """在卡片内粘贴封面图片（大封面）"""
        cover_img = None
        mask = None
        output = None
        try:
            path = Path(cover_path)
            if not path.exists():
                return
            with Image.open(path) as source:
                cover_img = source.resize((grid.COVER_SIZE, grid.COVER_SIZE), LANCZOS)
            
            cover_x = card_x + grid.CARD_WIDTH - grid.COVER_SIZE - grid.CARD_PADDING
            cover_y = card_y + (grid.CARD_HEIGHT - grid.COVER_SIZE) // 2
            
            mask = Image.new('L', (grid.COVER_SIZE, grid.COVER_SIZE), 0)
            mask_draw = ImageDraw.Draw(mask)
            mask_draw.rounded_rectangle([0, 0, grid.COVER_SIZE, grid.COVER_SIZE], radius=10, fill=255)
            
            output = Image.new('RGBA', cover_img.size, (0, 0, 0, 0))
            output.paste(cover_img, (0, 0))
            output.putalpha(mask)
            
            img.paste(output, (cover_x, cover_y), output)
        except Exception as e:
            logger.warning(f"Failed to load cover: {e}")
        finally:
            for tmp_img in (output, mask, cover_img):
                if tmp_img is not None:
                    tmp_img.close()
    
    def save_image(self, img: Image.Image, output_dir: Path, prefix: str = "quiz") -> Optional[str]:
        """保存图片并返回路径"""
        try:
            os.makedirs(output_dir, exist_ok=True)
            filepath = output_dir / f"{prefix}_{time.time_ns()}.png"
            img.save(filepath)
            return str(filepath)
        except (IOError, OSError) as e:
            logger.error(f"Failed to save image: {e}")
            return None
    
    def create_ranking_image(self, rows: List[Tuple], output_dir: Path) -> Optional[str]:
        """渲染与猜卡面排行榜一致的横向表格图片（Pilmoji 远端异常自动降级并熔断）"""
        base_img = None
        rgba_img = None
        white_overlay = None
        img = None
        try:
            width = 850
            base_height = 250
            item_height = 70
            height = base_height + len(rows) * item_height

            bg_color_start = (230, 240, 255)
            bg_color_end = (200, 210, 240)
            base_img = Image.new("RGB", (width, height), bg_color_start)
            draw_bg = ImageDraw.Draw(base_img)
            for y in range(height):
                r = int(bg_color_start[0] + (bg_color_end[0] - bg_color_start[0]) * y / height)
                g = int(bg_color_start[1] + (bg_color_end[1] - bg_color_start[1]) * y / height)
                b = int(bg_color_start[2] + (bg_color_end[2] - bg_color_start[2]) * y / height)
                draw_bg.line([(0, y), (width, y)], fill=(r, g, b))

            rgba_img = base_img.convert("RGBA")
            white_overlay = Image.new("RGBA", rgba_img.size, (255, 255, 255, 100))
            img = Image.alpha_composite(rgba_img, white_overlay)

            title_text = "PJSK歌词猜曲排行榜"
            font_color = (30, 30, 50)
            shadow_color = (180, 180, 190, 128)
            header_color = (80, 90, 120)
            score_color = (235, 120, 20)
            accuracy_color = (0, 128, 128)

            draw = ImageDraw.Draw(img)
            pilmoji_ctx = None
            if self._is_pilmoji_available():
                try:
                    pilmoji_ctx = Pilmoji(img)
                except Exception as err:
                    self._trip_pilmoji_breaker(err)
                    pilmoji_ctx = None

            try:
                center_x, title_y = int(width / 2), 80
                self._draw_safe_text(
                    img, draw, pilmoji_ctx, (center_x + 2, title_y + 2), title_text,
                    font=self.ranking_title_font, fill=shadow_color, anchor="mm", emoji_position_offset=(0, 6),
                )
                self._draw_safe_text(
                    img, draw, pilmoji_ctx, (center_x, title_y), title_text,
                    font=self.ranking_title_font, fill=font_color, anchor="mm", emoji_position_offset=(0, 6),
                )

                headers = ["排名", "玩家", "总分", "正确率", "总次数"]
                col_positions_header = [40, 150, 500, 610, 720]
                title_height = self._measure_safe_text(draw, title_text, self.ranking_title_font)[1]
                current_y = title_y + int(title_height / 2) + 45
                for header in headers:
                    self._draw_safe_text(
                        img, draw, pilmoji_ctx, (col_positions_header.pop(0), current_y), header,
                        font=self.header_font, fill=header_color,
                    )

                current_y += 55
                rank_icons = ["🥇", "🥈", "🥉"]

                for i, row in enumerate(rows):
                    user_id = str(row[0] if row[0] is not None else "")
                    safe_user_name = " ".join(str(row[1] or "未知用户").split()) or "未知用户"
                    raw_custom = row[2]
                    safe_custom_name = " ".join(str(raw_custom).split()) if raw_custom else ""
                    score_val = int(row[3] or 0)
                    attempts_val = int(row[4] or 0)
                    correct_val = int(row[5] or 0)
                    is_unbound_official = len(row) > 6 and bool(row[6])
                    display_name = safe_custom_name if safe_custom_name else safe_user_name
                    accuracy = f"{(correct_val * 100 / attempts_val if attempts_val > 0 else 0):.1f}%"

                    rank = i + 1
                    col_positions = [40, 150, 500, 610, 720]
                    rank_num_align_x = 130
                    self._draw_safe_text(
                        img, draw, pilmoji_ctx, (rank_num_align_x, current_y), str(rank),
                        font=self.body_font, fill=font_color, anchor="ra",
                    )

                    if i < 3:
                        self._draw_safe_text(
                            img, draw, pilmoji_ctx, (col_positions[0], current_y - 30), rank_icons[i],
                            font=self.medal_font, fill=font_color,
                        )

                    name_x = col_positions[1]
                    if is_unbound_official:
                        badge_text = "未绑定QQ"
                        badge_text_width = self._measure_safe_text(draw, badge_text, self.id_font)[0]
                        badge_width = badge_text_width + 16
                        badge_height = 26
                        badge_y = current_y + 3
                        draw.rounded_rectangle(
                            [name_x, badge_y, name_x + badge_width, badge_y + badge_height],
                            radius=8,
                            fill=(115, 125, 150, 230),
                        )
                        self._draw_safe_text(
                            img, draw, pilmoji_ctx, (name_x + 8, badge_y + 4), badge_text,
                            font=self.id_font, fill=(255, 255, 255, 255),
                        )
                        name_x += badge_width + 10

                    max_name_width = max(40, col_positions[2] - name_x - 20)
                    display_name = self._truncate_text(draw, display_name, self.body_font, max_name_width)

                    self._draw_safe_text(
                        img, draw, pilmoji_ctx, (name_x, current_y), display_name,
                        font=self.body_font, fill=font_color,
                    )
                    id_text = f"{safe_user_name} ID: {user_id}"
                    max_id_width = max(40, col_positions[2] - col_positions[1] - 20)
                    id_text = self._truncate_text(draw, id_text, self.id_font, max_id_width)
                    self._draw_safe_text(
                        img, draw, pilmoji_ctx, (col_positions[1], current_y + 32), id_text,
                        font=self.id_font, fill=header_color,
                    )
                    self._draw_safe_text(
                        img, draw, pilmoji_ctx, (col_positions[2], current_y), str(score_val),
                        font=self.body_font, fill=score_color,
                    )
                    self._draw_safe_text(
                        img, draw, pilmoji_ctx, (col_positions[3], current_y), accuracy,
                        font=self.body_font, fill=accuracy_color,
                    )
                    self._draw_safe_text(
                        img, draw, pilmoji_ctx, (col_positions[4], current_y), str(attempts_val),
                        font=self.body_font, fill=font_color,
                    )

                    separator_y = current_y + 60
                    if i < len(rows) - 1:
                        draw.line([(30, separator_y), (width - 30, separator_y)], fill=(200, 200, 210, 128), width=1)

                    current_y += 70

                footer_text = f"Generated on {datetime.now().strftime('%Y-%m-%d %H:%M:%S')}"
                footer_y = height - 25
                self._draw_safe_text(
                    img, draw, pilmoji_ctx, (center_x, footer_y), footer_text,
                    font=self.id_font, fill=header_color, anchor="ms",
                )
            finally:
                if pilmoji_ctx is not None:
                    try:
                        pilmoji_ctx.close()
                    except Exception:
                        pass

            os.makedirs(output_dir, exist_ok=True)
            img_path = output_dir / f"ranking_{time.time_ns()}.png"
            img.save(img_path)
            return str(img_path)

        except Exception as e:
            logger.error(f"渲染排行榜图片失败: {e}", exc_info=True)
            return None
        finally:
            for tmp_img in (img, white_overlay, rgba_img, base_img):
                if tmp_img is not None:
                    tmp_img.close()
    def _get_text_height(self, draw: ImageDraw.ImageDraw, text: str, font: ImageFont.FreeTypeFont) -> int:
        """获取文本高度"""
        try:
            bbox = draw.textbbox((0, 0), text, font=font)
            return bbox[3] - bbox[1]
        except AttributeError:
            return font.getsize(text)[1]


def _ensure_user_stats_composite_key(cursor):
    """把旧库的 user_id 单主键升级为 (user_id, platform_name)。"""
    columns = cursor.execute("PRAGMA table_info(user_stats)").fetchall()
    pk_columns = [
        str(column[1])
        for column in sorted(columns, key=lambda column: int(column[5] or 0))
        if int(column[5] or 0) > 0
    ]
    if pk_columns == ["user_id", "platform_name"]:
        return

    cursor.execute("DROP TABLE IF EXISTS user_stats_new")
    cursor.execute(
        """
        CREATE TABLE user_stats_new (
            user_id TEXT NOT NULL,
            user_name TEXT,
            custom_name TEXT,
            score INTEGER DEFAULT 0,
            attempts INTEGER DEFAULT 0,
            correct_attempts INTEGER DEFAULT 0,
            last_play_date TEXT,
            daily_plays INTEGER DEFAULT 0,
            platform_name TEXT NOT NULL DEFAULT 'aiocqhttp',
            PRIMARY KEY (user_id, platform_name)
        )
        """
    )
    cursor.execute(
        """
        INSERT INTO user_stats_new (
            user_id, user_name, custom_name, score, attempts, correct_attempts,
            last_play_date, daily_plays, platform_name
        )
        SELECT
            user_id, user_name, custom_name, score, attempts, correct_attempts,
            last_play_date, daily_plays,
            COALESCE(NULLIF(platform_name, ''), 'aiocqhttp')
        FROM user_stats
        """
    )
    cursor.execute("DROP TABLE user_stats")
    cursor.execute("ALTER TABLE user_stats_new RENAME TO user_stats")
    cursor.execute("CREATE INDEX IF NOT EXISTS idx_score ON user_stats(score DESC)")


class DatabaseManager:
    """数据库管理器"""
    
    def __init__(self, db_path: str):
        self.db_path = db_path
        self._user_rank_cache: LRUDict = LRUDict(max_size=500)
        self._rank_cache_lock = threading.Lock()
        self._cache_ttl = 60
        self._init_db()
    
    def _init_db(self):
        """初始化数据库"""
        with self._get_connection() as conn:
            conn.execute("PRAGMA journal_mode=WAL")
            cursor = conn.cursor()
            cursor.execute("""
                CREATE TABLE IF NOT EXISTS user_stats (
                    user_id TEXT PRIMARY KEY,
                    user_name TEXT,
                    custom_name TEXT,
                    score INTEGER DEFAULT 0,
                    attempts INTEGER DEFAULT 0,
                    correct_attempts INTEGER DEFAULT 0,
                    last_play_date TEXT,
                    daily_plays INTEGER DEFAULT 0
                )
            """)
            cursor.execute("CREATE INDEX IF NOT EXISTS idx_score ON user_stats(score DESC)")
            cursor.execute("PRAGMA table_info(user_stats)")
            columns = [column[1] for column in cursor.fetchall()]
            if 'custom_name' not in columns:
                cursor.execute("ALTER TABLE user_stats ADD COLUMN custom_name TEXT")
            if 'platform_name' not in columns:
                cursor.execute(
                    "ALTER TABLE user_stats ADD COLUMN platform_name TEXT NOT NULL DEFAULT 'aiocqhttp'"
                )
            cursor.execute("""
                CREATE TABLE IF NOT EXISTS account_bindings (
                    official_platform TEXT NOT NULL,
                    official_user_id TEXT NOT NULL,
                    qq_user_id TEXT NOT NULL,
                    bound_at TEXT NOT NULL,
                    PRIMARY KEY (official_platform, official_user_id)
                )
            """)
            cursor.execute(
                "CREATE INDEX IF NOT EXISTS idx_account_bindings_qq "
                "ON account_bindings(official_platform, qq_user_id)"
            )
            cursor.execute(
                "CREATE INDEX IF NOT EXISTS idx_account_bindings_qq_user "
                "ON account_bindings(qq_user_id)"
            )
            legacy_rows = cursor.execute(
                "SELECT user_id FROM user_stats WHERE platform_name = ?",
                (DEFAULT_PLATFORM_NAME,),
            ).fetchall()
            for (legacy_user_id,) in legacy_rows:
                if OFFICIAL_QID_PATTERN.fullmatch(str(legacy_user_id)):
                    cursor.execute(
                        "UPDATE user_stats SET platform_name = ? WHERE user_id = ?",
                        (OFFICIAL_PLATFORM_NAME, legacy_user_id),
                    )
            _ensure_user_stats_composite_key(cursor)
            conn.commit()
    
    @contextmanager
    def _get_connection(self) -> Generator[sqlite3.Connection, None, None]:
        """获取数据库连接的上下文管理器（WAL 仅在 _init_db 设置一次）。"""
        conn = sqlite3.connect(self.db_path, timeout=30.0)
        try:
            conn.execute("PRAGMA busy_timeout=15000")
            conn.execute("PRAGMA synchronous=NORMAL")
            conn.execute("PRAGMA mmap_size=0")
            conn.execute("PRAGMA temp_store=FILE")
            conn.execute("PRAGMA cache_size=-2048")
            conn.execute("PRAGMA journal_size_limit=67108864")
            yield conn
        finally:
            conn.close()
    
    def _invalidate_rank_cache(self):
        """清除排名缓存"""
        with self._rank_cache_lock:
            self._user_rank_cache.clear()

    def resolve_user_id(self, platform_name: str, user_id: str) -> str:
        """将已绑定的官方机器人 QID 解析为普通 QQ 号（兼容 openid 大小写）。"""
        normalized = str(platform_name or DEFAULT_PLATFORM_NAME).strip().lower()
        raw_id = str(user_id)
        if normalized not in OFFICIAL_PLATFORM_NAMES:
            return raw_id
        with self._get_connection() as conn:
            row = conn.execute(
                "SELECT qq_user_id FROM account_bindings "
                "WHERE official_platform = ? AND official_user_id = ?",
                (OFFICIAL_PLATFORM_NAME, raw_id),
            ).fetchone()
            if row is None:
                row = conn.execute(
                    "SELECT qq_user_id FROM account_bindings "
                    "WHERE official_platform = ? AND official_user_id = ? COLLATE NOCASE",
                    (OFFICIAL_PLATFORM_NAME, raw_id),
                ).fetchone()
        return str(row[0]) if row else raw_id

    def count_qq_bindings(self, qq_user_id: str) -> int:
        """统计某个普通 QQ 号已绑定的官方账号数量（上限 MAX_BINDINGS_PER_QQ）。"""
        with self._get_connection() as conn:
            row = conn.execute(
                "SELECT COUNT(*) FROM account_bindings "
                "WHERE official_platform = ? AND qq_user_id = ?",
                (OFFICIAL_PLATFORM_NAME, str(qq_user_id).strip()),
            ).fetchone()
        return int(row[0]) if row else 0

    def bind_official_account(
        self,
        official_user_id: str,
        qq_user_id: str,
        force: bool = False,
    ) -> bool:
        """合并官方机器人账号在本插件内的历史数据并记录绑定关系。"""
        source_id = str(official_user_id).strip()
        target_id = str(qq_user_id).strip()
        if not source_id or not re.fullmatch(r"\d{5,12}", target_id) or source_id == target_id:
            return False

        with self._get_connection() as conn:
            try:
                conn.execute("BEGIN IMMEDIATE")
                if conn.execute(
                    "SELECT 1 FROM account_bindings WHERE official_platform = ? AND official_user_id = ?",
                    (OFFICIAL_PLATFORM_NAME, source_id),
                ).fetchone():
                    conn.rollback()
                    return False

                bound_count = conn.execute(
                    "SELECT COUNT(*) FROM account_bindings "
                    "WHERE official_platform = ? AND qq_user_id = ?",
                    (OFFICIAL_PLATFORM_NAME, target_id),
                ).fetchone()
                if not force and int(bound_count[0] or 0) >= MAX_BINDINGS_PER_QQ:
                    conn.rollback()
                    return False

                fields = "user_name, custom_name, score, attempts, correct_attempts, last_play_date, daily_plays"
                source_row = conn.execute(
                    f"SELECT {fields} FROM user_stats WHERE user_id = ? AND platform_name = ?",
                    (source_id, OFFICIAL_PLATFORM_NAME),
                ).fetchone()
                target_row = conn.execute(
                    f"SELECT {fields} FROM user_stats WHERE user_id = ? AND platform_name = ?",
                    (target_id, DEFAULT_PLATFORM_NAME),
                ).fetchone()

                if source_row and target_row:
                    source_name, source_custom, source_score, source_attempts, source_correct, source_date, source_daily = source_row
                    target_name, target_custom, target_score, target_attempts, target_correct, target_date, target_daily = target_row
                    source_date = source_date or ""
                    target_date = target_date or ""
                    if source_date == target_date:
                        merged_date = source_date or None
                        merged_daily = int(source_daily or 0) + int(target_daily or 0)
                    elif source_date > target_date:
                        merged_date = source_date or None
                        merged_daily = int(source_daily or 0)
                    else:
                        merged_date = target_date or None
                        merged_daily = int(target_daily or 0)
                    conn.execute(
                        "UPDATE user_stats SET user_name = ?, custom_name = ?, score = ?, attempts = ?, "
                        "correct_attempts = ?, last_play_date = ?, daily_plays = ? WHERE user_id = ? AND platform_name = ?",
                        (
                            target_name or source_name,
                            target_custom or source_custom,
                            int(target_score or 0) + int(source_score or 0),
                            int(target_attempts or 0) + int(source_attempts or 0),
                            int(target_correct or 0) + int(source_correct or 0),
                            merged_date,
                            merged_daily,
                            target_id,
                            DEFAULT_PLATFORM_NAME,
                        ),
                    )
                elif source_row:
                    source_name, source_custom, source_score, source_attempts, source_correct, source_date, source_daily = source_row
                    conn.execute(
                        "UPDATE user_stats SET user_id = ?, platform_name = ? WHERE user_id = ? AND platform_name = ?",
                        (target_id, DEFAULT_PLATFORM_NAME, source_id, OFFICIAL_PLATFORM_NAME),
                    )

                conn.execute(
                    "INSERT INTO account_bindings (official_platform, official_user_id, qq_user_id, bound_at) VALUES (?, ?, ?, ?)",
                    (OFFICIAL_PLATFORM_NAME, source_id, target_id, time.strftime("%Y-%m-%d %H:%M:%S")),
                )
                if source_row and target_row:
                    conn.execute(
                        "DELETE FROM user_stats WHERE user_id = ? AND platform_name = ?",
                        (source_id, OFFICIAL_PLATFORM_NAME),
                    )
                conn.commit()
                self._invalidate_rank_cache()
                return True
            except Exception as exc:
                conn.rollback()
                logger.error(f"绑定歌词猜曲官方机器人账号失败: {exc}", exc_info=True)
                return False

    def unbind_official_account(self, official_user_id: str) -> bool:
        """解除官方账号的绑定关系（只删绑定行，已迁移合并的历史分数不回退）。"""
        source_id = str(official_user_id).strip()
        if not source_id:
            return False
        with self._get_connection() as conn:
            try:
                conn.execute("BEGIN IMMEDIATE")
                if not conn.execute(
                    "SELECT 1 FROM account_bindings WHERE official_platform = ? AND official_user_id = ?",
                    (OFFICIAL_PLATFORM_NAME, source_id),
                ).fetchone():
                    conn.rollback()
                    return False
                conn.execute(
                    "DELETE FROM account_bindings WHERE official_platform = ? AND official_user_id = ?",
                    (OFFICIAL_PLATFORM_NAME, source_id),
                )
                conn.commit()
                self._invalidate_rank_cache()
                return True
            except Exception as exc:
                conn.rollback()
                logger.error(f"解绑歌词猜曲官方机器人账号失败: {exc}", exc_info=True)
                return False

    def get_user_stats(self, user_id: str, platform_name: str = DEFAULT_PLATFORM_NAME) -> Optional[Tuple]:
        """获取用户统计"""
        with self._get_connection() as conn:
            cursor = conn.cursor()
            cursor.execute(
                "SELECT score, attempts, correct_attempts, last_play_date, daily_plays "
                "FROM user_stats WHERE user_id = ? AND platform_name = ?",
                (user_id, platform_name)
            )
            return cursor.fetchone()
    
    def get_user_rank(self, score: int, platform_name: str = DEFAULT_PLATFORM_NAME) -> int:
        """获取用户排名（带线程安全有界缓存，排除已绑定官机残留行，与排行榜口径一致）"""
        current_time = time.time()
        score_val = int(score or 0)

        cache_key = score_val
        with self._rank_cache_lock:
            cached = self._user_rank_cache.get(cache_key)
            if cached is not None:
                cached_rank, cached_time = cached
                if current_time - cached_time < self._cache_ttl:
                    return cached_rank

        with self._get_connection() as conn:
            cursor = conn.cursor()
            cursor.execute(
                "SELECT COUNT(*) FROM user_stats AS s "
                "LEFT JOIN account_bindings AS b "
                "ON b.official_platform = s.platform_name AND b.official_user_id = s.user_id "
                "WHERE s.score > ? AND (b.official_user_id IS NULL OR s.platform_name != ?)",
                (score_val, OFFICIAL_PLATFORM_NAME),
            )
            rank = int(cursor.fetchone()[0]) + 1

        with self._rank_cache_lock:
            self._user_rank_cache[cache_key] = (rank, current_time)
        return rank
    
    def update_user_game_result(
        self,
        user_id: str,
        user_name: str,
        score: int,
        correct: bool,
        platform_name: str = DEFAULT_PLATFORM_NAME,
    ):
        """原子性更新用户游戏结果（使用纯SQL原子操作）"""
        today = time.strftime("%Y-%m-%d")
        with self._get_connection() as conn:
            cursor = conn.cursor()
            cursor.execute(
                """INSERT INTO user_stats (
                       user_id, user_name, platform_name, score, attempts,
                       correct_attempts, last_play_date, daily_plays
                   )
                   VALUES (?, ?, ?, ?, 1, ?, ?, 0)
                   ON CONFLICT(user_id, platform_name) DO UPDATE SET
                       score = COALESCE(user_stats.score, 0) + excluded.score,
                       attempts = COALESCE(user_stats.attempts, 0) + 1,
                       correct_attempts = COALESCE(user_stats.correct_attempts, 0) + excluded.correct_attempts,
                       user_name = excluded.user_name
                """,
                (user_id, user_name, platform_name, score, 1 if correct else 0, today),
            )
            conn.commit()
            self._invalidate_rank_cache()
    
    def update_user_play(
        self,
        user_id: str,
        user_name: str,
        platform_name: str = DEFAULT_PLATFORM_NAME,
    ):
        """更新用户游戏记录"""
        today = time.strftime("%Y-%m-%d")
        with self._get_connection() as conn:
            cursor = conn.cursor()
            cursor.execute(
                """
                INSERT INTO user_stats (
                    user_id, user_name, platform_name, last_play_date, daily_plays
                )
                VALUES (?, ?, ?, ?, 1)
                ON CONFLICT(user_id, platform_name) DO UPDATE SET
                    user_name = excluded.user_name,
                    daily_plays = CASE
                        WHEN user_stats.last_play_date = excluded.last_play_date
                        THEN COALESCE(user_stats.daily_plays, 0) + 1
                        ELSE 1
                    END,
                    last_play_date = excluded.last_play_date
                """,
                (user_id, user_name, platform_name, today),
            )
            conn.commit()

    def consume_daily_play(
        self,
        user_id: str,
        user_name: str,
        daily_limit: int,
        platform_name: str = DEFAULT_PLATFORM_NAME,
    ) -> bool:
        """原子检查并扣减今日开局次数，避免跨群并发绕过每日上限。"""
        today = time.strftime("%Y-%m-%d")
        with self._get_connection() as conn:
            try:
                conn.execute("BEGIN IMMEDIATE")
                row = conn.execute(
                    "SELECT daily_plays, last_play_date FROM user_stats "
                    "WHERE user_id = ? AND platform_name = ?",
                    (user_id, platform_name),
                ).fetchone()
                current_plays = int(row[0] or 0) if (row and row[1] == today) else 0
                if daily_limit >= 0 and current_plays >= daily_limit:
                    conn.rollback()
                    return False
                conn.execute(
                    """
                    INSERT INTO user_stats (
                        user_id, user_name, platform_name, last_play_date, daily_plays
                    )
                    VALUES (?, ?, ?, ?, 1)
                    ON CONFLICT(user_id, platform_name) DO UPDATE SET
                        user_name = excluded.user_name,
                        daily_plays = CASE
                            WHEN user_stats.last_play_date = excluded.last_play_date
                            THEN COALESCE(user_stats.daily_plays, 0) + 1
                            ELSE 1
                        END,
                        last_play_date = excluded.last_play_date
                    """,
                    (user_id, user_name, platform_name, today),
                )
                conn.commit()
                return True
            except Exception:
                conn.rollback()
                raise

    def refund_daily_play(
        self,
        user_id: str,
        platform_name: str = DEFAULT_PLATFORM_NAME,
    ) -> None:
        """开局消息发送失败时退回刚刚扣减的一次今日次数。"""
        today = time.strftime("%Y-%m-%d")
        with self._get_connection() as conn:
            conn.execute(
                "UPDATE user_stats SET daily_plays = MAX(0, COALESCE(daily_plays, 0) - 1) "
                "WHERE user_id = ? AND platform_name = ? AND last_play_date = ?",
                (user_id, platform_name, today),
            )
            conn.commit()
    
    def update_user_score(
        self,
        user_id: str,
        user_name: str,
        score: int,
        correct: bool,
        platform_name: str = DEFAULT_PLATFORM_NAME,
    ):
        """更新用户分数"""
        today = time.strftime("%Y-%m-%d")
        with self._get_connection() as conn:
            cursor = conn.cursor()
            cursor.execute(
                """
                INSERT INTO user_stats (
                    user_id, user_name, platform_name, score, attempts,
                    correct_attempts, last_play_date, daily_plays
                )
                VALUES (?, ?, ?, ?, 1, ?, ?, 0)
                ON CONFLICT(user_id, platform_name) DO UPDATE SET
                    score = COALESCE(user_stats.score, 0) + excluded.score,
                    attempts = COALESCE(user_stats.attempts, 0) + 1,
                    correct_attempts = COALESCE(user_stats.correct_attempts, 0)
                        + excluded.correct_attempts,
                    user_name = excluded.user_name
                """,
                (
                    user_id,
                    user_name,
                    platform_name,
                    score,
                    1 if correct else 0,
                    today,
                ),
            )
            conn.commit()
            self._invalidate_rank_cache()
    
    def can_play_today(
        self,
        user_id: str,
        daily_limit: int,
        platform_name: str = DEFAULT_PLATFORM_NAME,
    ) -> bool:
        """检查用户今日是否还能游戏"""
        if daily_limit < 0:
            return True
        
        today = time.strftime("%Y-%m-%d")
        with self._get_connection() as conn:
            cursor = conn.cursor()
            cursor.execute(
                "SELECT daily_plays, last_play_date FROM user_stats "
                "WHERE user_id = ? AND platform_name = ?",
                (user_id, platform_name),
            )
            user_data = cursor.fetchone()
            if user_data and user_data[1] == today:
                return int(user_data[0] or 0) < daily_limit
            return True
    
    def set_custom_name(
        self,
        user_id: str,
        user_name: str,
        custom_name: Optional[str],
        platform_name: str = DEFAULT_PLATFORM_NAME,
    ) -> bool:
        """设置自定义名称，返回是否成功"""
        today = time.strftime("%Y-%m-%d")
        with self._get_connection() as conn:
            cursor = conn.cursor()
            cursor.execute(
                "SELECT user_id FROM user_stats WHERE user_id = ? AND platform_name = ?",
                (user_id, platform_name),
            )
            exists = cursor.fetchone() is not None
            
            if custom_name:
                if exists:
                    cursor.execute(
                        "UPDATE user_stats SET custom_name = ? WHERE user_id = ? AND platform_name = ?",
                        (custom_name, user_id, platform_name),
                    )
                else:
                    cursor.execute(
                        """
                        INSERT INTO user_stats (
                            user_id, user_name, custom_name, platform_name,
                            score, attempts, correct_attempts, last_play_date, daily_plays
                        )
                        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
                        ON CONFLICT(user_id, platform_name) DO UPDATE SET
                            user_name = excluded.user_name,
                            custom_name = excluded.custom_name
                        """,
                        (user_id, user_name, custom_name, platform_name, 0, 0, 0, today, 0)
                    )
            elif exists:
                cursor.execute(
                    "UPDATE user_stats SET custom_name = NULL WHERE user_id = ? AND platform_name = ?",
                    (user_id, platform_name),
                )
            else:
                return False
            
            conn.commit()
            return True
    
    def get_ranking(self, limit: int) -> List[Tuple]:
        """获取排行榜数据（过滤 0 分与已绑定官机残留行，稳定排序）"""
        with self._get_connection() as conn:
            cursor = conn.cursor()
            cursor.execute(
                "SELECT s.user_id, s.user_name, s.custom_name, s.score, s.attempts, s.correct_attempts, "
                "CASE WHEN s.platform_name = ? AND b.official_user_id IS NULL THEN 1 ELSE 0 END "
                "FROM user_stats AS s "
                "LEFT JOIN account_bindings AS b "
                "ON b.official_platform = s.platform_name AND b.official_user_id = s.user_id "
                "WHERE s.score > 0 "
                "AND (b.official_user_id IS NULL OR s.platform_name != ?) "
                "ORDER BY s.score DESC, s.correct_attempts DESC, s.user_id ASC LIMIT ?",
                (OFFICIAL_PLATFORM_NAME, OFFICIAL_PLATFORM_NAME, max(1, int(limit))),
            )
            return cursor.fetchall()


class NonAnswerSkipFilter(SessionFilter):
    """让明显不是答案的消息绕开对局 waiter，并用插件命名空间隔离会话键。

    AstrBot 4.30 的 SessionFilter 只能决定「会话键」：命中 waiter 的事件一定会被
    stop_event 吞掉。歌词猜曲仅接受控制词与 1..N 数字选项，其余群聊消息与其他
    插件的指令全部路由到跳过键，避免误吞。
    """

    NAMESPACE = "guess_lyrics"
    CONTROL_WORDS = {"退出", "退出本局", "仅退出本局", "退出自动模式"}

    def __init__(self, max_option: int = Config.DEFAULT_OPTION_COUNT) -> None:
        self._registered = False
        self._target_session: Optional[str] = None
        self._max_option = max(1, int(max_option))

    def filter(self, event: AstrMessageEvent) -> str:
        base = f"{self.NAMESPACE}:{event.unified_msg_origin}"
        if not self._registered:
            self._registered = True
            self._target_session = base
            return base
        if self._target_session is not None and base != self._target_session:
            return f"{self.NAMESPACE}:skip:{id(event)}"

        text = (event.message_str or "").strip()
        stripped = _strip_optional_prefix(text)
        if stripped in self.CONTROL_WORDS:
            return base

        is_bare_numeric = (
            stripped.isascii()
            and stripped.isdigit()
            and 1 <= int(stripped) <= self._max_option
        )
        if _has_command_handler(event, text, is_bare_numeric):
            return f"{self.NAMESPACE}:skip:{id(event)}"
        if is_bare_numeric:
            return base
        return f"{self.NAMESPACE}:skip:{id(event)}"


@register(PLUGIN_NAME, PLUGIN_AUTHOR, PLUGIN_DESCRIPTION, PLUGIN_VERSION, PLUGIN_REPO_URL)
class GuessLyricsPlugin(Star):
    """PJSK 歌词猜曲插件主类"""
    
    def __init__(self, context: Context, config: 'AstrBotConfig'):
        super().__init__(context)
        self.config = config
        
        self.plugin_dir = Path(os.path.dirname(__file__))
        self.resources_dir = self.plugin_dir / "res"
        
        self.plugin_data_path = StarTools.get_data_dir(self.name)
        self.lyrics_dir = self.resources_dir / "lyrics"
        self.jacket_cache_dir = self.plugin_data_path / "jacket_cache"
        self.output_dir = self.plugin_data_path / "output"
        self.local_data_dir = self.plugin_data_path / "local_data"
        
        self._ensure_directories()
        
        self.db_path = str(self.plugin_data_path / "guess_lyrics_data.db")
        self.db = DatabaseManager(self.db_path)
        
        songs_file = self.resources_dir / "songs.json"
        aliases_file = self.resources_dir / "aliases.json"
        self.data_manager = LocalDataManager(
            self.local_data_dir, 
            songs_file if songs_file.exists() else None,
            aliases_file if aliases_file.exists() else None
        )
        
        self.cloud_jacket_loader = CloudJacketLoader(self.jacket_cache_dir, self.config)
        
        font_path = self.resources_dir / "font.ttf"
        self.image_generator = ImageGenerator(font_path if font_path.exists() else None)
        
        self.active_game_sessions: set = set()
        self.game_sessions: Dict[str, GameSession] = LRUDict(max_size=Config.MAX_SESSION_CACHE_SIZE)
        self.session_locks: Dict[str, asyncio.Lock] = LRUDict(max_size=Config.MAX_SESSION_CACHE_SIZE)
        self.last_game_end_time: Dict[str, float] = LRUDict(max_size=Config.MAX_SESSION_CACHE_SIZE)
        self._lock_creation_lock = asyncio.Lock()
        self._background_tasks: set[asyncio.Task] = set()
        self._stopping = False
        self.song_manager: Optional[LocalSongManager] = None
        self.data_initialized = False

        self.auto_sessions: set = set()
        self.auto_stop_events: Dict[str, asyncio.Event] = LRUDict(max_size=Config.MAX_SESSION_CACHE_SIZE)

        # --- 题库服务器偏好与 master 数据自动同步 ---
        self.server_prefs_path = self.plugin_data_path / "session_servers.json"
        self.server_prefs: dict = self._load_server_prefs()
        self.master_data = MasterDataService(
            self.plugin_data_path,
            update_interval_hours=int(config.get("update_interval_hours", 24)),
            shared_cache_dir=config.get("shared_masterdata_dir"),
        )
        self.master_data.on_songs_updated = self._on_master_updated

        self._cleanup_output_dir()
        self._cleanup_task = self._track_task(asyncio.create_task(self._periodic_cleanup()))
        self._init_task = self._track_task(asyncio.create_task(self._startup_sequence()))
        self._master_task = self._init_task

        logger.info(f"PJSK Guess Lyrics Plugin initialized (v{PLUGIN_VERSION})")

        # 中央 QQ 官方机器人绑定适配器（绑定结果扇出 / 旧命令委托）
        self.binding_adapter = BindingAdapter(self)

    # --- 题库服务器与 master 数据同步 ---

    def _track_task(self, task: asyncio.Task) -> asyncio.Task:
        self._background_tasks.add(task)
        task.add_done_callback(self._background_tasks.discard)
        return task

    async def _startup_sequence(self):
        """串行启动本地初始化与 master 同步，避免启动期重复扫描 640+ 歌词文件。"""
        if self._stopping:
            return
        await self._initialize_data()
        if self._stopping:
            return
        await self._start_master_data()

    async def _start_master_data(self):
        """启动歌曲题库自动同步服务。"""
        if self._stopping:
            return
        try:
            await self.master_data.start()
        except asyncio.CancelledError:
            raise
        except Exception as e:
            logger.error(f"题库同步服务启动失败: {e}", exc_info=True)

    def _load_server_prefs(self) -> dict:
        try:
            if self.server_prefs_path.exists():
                return json.loads(self.server_prefs_path.read_text(encoding="utf-8"))
        except Exception as e:
            logger.warning(f"加载题库服务器偏好失败: {e}")
        return {}

    def _save_server_prefs(self):
        try:
            _atomic_write_text(
                self.server_prefs_path,
                json.dumps(self.server_prefs, ensure_ascii=False, indent=1),
            )
        except Exception as e:
            logger.warning(f"保存题库服务器偏好失败: {e}")

    def _server_for_session(self, session_id: str) -> str:
        saved = self.server_prefs.get(session_id)
        if saved in (SERVER_JP, SERVER_SC):
            return saved
        default = str(self.config.get("default_server", SERVER_JP)).lower()
        return SERVER_SC if default == SERVER_SC else SERVER_JP

    def _rebuild_song_manager_from_union(self, union: List[dict]) -> LocalSongManager:
        self.data_manager.apply_master_songs(union, replace=True)
        return LocalSongManager(
            self.lyrics_dir,
            self.data_manager,
            self.cloud_jacket_loader,
        )

    async def _on_master_updated(self):
        """master 数据更新后在工作线程重建歌名/翻译/别名映射与歌曲管理器。"""
        if self._stopping:
            return
        try:
            union: List[dict] = []
            seen: set = set()
            for server in (SERVER_JP, SERVER_SC):
                for song in self.master_data.get_songs(server):
                    if song.get("id") not in seen:
                        seen.add(song.get("id"))
                        union.append(song)
            if not union:
                return
            song_manager = await asyncio.to_thread(self._rebuild_song_manager_from_union, union)
            if self._stopping:
                return
            self.song_manager = song_manager
            self.data_initialized = True
            logger.info(f"[歌词猜曲] 题库已随 master 数据更新，当前本地可猜歌曲 {len(self.song_manager.songs)} 首。")
        except asyncio.CancelledError:
            raise
        except Exception as e:
            logger.error(f"应用 master 题库数据失败: {e}", exc_info=True)

    def _get_pool_for_session(self, session_id: str, server: Optional[str] = None) -> List[SongInfo]:
        """获取会话当前服务器的曲池（本地 lrc 歌词 ∩ 对应服务器 master 曲目）。"""
        target_server = server or self._server_for_session(session_id)
        if self.song_manager is None:
            return []
        master_ids = {s.get("id") for s in self.master_data.get_songs(target_server)}
        if not master_ids:
            # master 题库未就绪：回退全部本地歌曲
            return self.song_manager.songs
        return [s for s in self.song_manager.songs if s.music_id in master_ids]

    # --- 官机 markdown 机制（与 PJSK Wordle 一致） ---

    def _build_connect_link(self, command: str, self_id: str, show: Optional[str] = None) -> str:
        """按配置模板生成 markdown 格式的指令连接。

        默认使用 QQ 官方机器人 markdown 消息的参数指令标签
        <qqbot-cmd-input>：点击后在聊天框填入指令，QQ 客户端发送时会自动 @ 官方机器人。
        show 为展示名（默认与指令一致）。可通过 connect_link_template 配置项适配环境，
        模板显式置空则退回纯文本"（连接：@官机 指令）"。
        """
        template = self.config.get("connect_link_template")
        if template is None or any(marker in str(template) for marker in _LEGACY_TEMPLATE_MARKERS):
            template = DEFAULT_CONNECT_TEMPLATE
        template = str(template).strip()
        if not template:
            return f"（连接：@{self_id} {command}）"
        display = show or command
        at_text = f"@{self_id} {command}"
        fmt_kwargs = dict(
            name=display,
            command=command,
            self_id=self_id,
            at_text=at_text,
            encoded_command=quote(command, safe=""),
            encoded_name=quote(display, safe=""),
            encoded_at_text=quote(at_text, safe=""),
        )
        try:
            return template.format(**fmt_kwargs)
        except (KeyError, ValueError, IndexError) as e:
            logger.warning(f"connect_link_template 模板格式无效，已回退默认模板: {e}")
            return DEFAULT_CONNECT_TEMPLATE.format(**fmt_kwargs)

    def _get_official_connect_id(self, event: AstrMessageEvent) -> str:
        """返回官机连接模板的兼容 ID；默认 qqbot-cmd-input 不依赖该值。"""
        return self._get_official_self_id(event) or "qq_official"

    def _get_official_self_id(self, event: AstrMessageEvent) -> str:
        return str(getattr(event.message_obj, "self_id", "") or "").strip()

    async def _send_markdown_text(self, event: AstrMessageEvent, text: str):
        """以 QQ 官方机器人 markdown 消息发送纯文本（含连接标签）。"""
        result = event.make_result()
        result.chain = [Comp.Plain(text)]
        result.use_markdown(True)
        await event.send(result)

    def _get_quick_entries(self) -> list[str]:
        """读取快捷入口配置；若列表为空则不显示快捷入口。"""
        entries = self.config.get("quick_entries")
        if not entries:
            return []
        cleaned = [str(x).strip() for x in entries if str(x).strip()]
        wordle = "Wordle"
        if wordle in cleaned:
            cleaned = [x for x in cleaned if x != wordle] + [wordle]
        return cleaned

    def _build_server_footer(self, event: AstrMessageEvent, server: str) -> List[str]:
        """构建结算消息的题库服务器尾部：官机附 markdown 连接入口与快捷入口，普通 QQ 仅提示指令。"""
        other = SERVER_SC if server == SERVER_JP else SERVER_JP
        switch_cmd = SWITCH_COMMANDS[server]
        connect_switch_cmd = CONNECT_SWITCH_COMMANDS[server]
        lines = [f"本局题库服务器：{SERVER_LABELS[server]}"]

        if self._get_event_platform_name(event) == OFFICIAL_PLATFORM_NAME:
            self_id = self._get_official_connect_id(event)
            if self_id:
                lines.append(self._build_connect_link(connect_switch_cmd, self_id))
                account_links = ["歌词猜曲个人分数", "歌词猜曲排行榜"]
                lines.append(
                    "  ".join(self._build_connect_link(name, self_id) for name in account_links)
                )
                entries = self._get_quick_entries()
                if entries:
                    lines.append("快捷入口：")
                    lines.append(
                        "  ".join(self._build_connect_link(name, self_id) for name in entries)
                    )
                return lines
        lines.append(f"你可以使用{switch_cmd}指令切换{SERVER_LABELS[other]}题库。")
        return lines

    async def _switch_server(self, event: AstrMessageEvent, server: str):
        """切换当前会话的题库服务器。"""
        if not self._is_group_allowed(event):
            reject_msg = self._get_whitelist_reject_message()
            if reject_msg:
                await event.send(event.plain_result(reject_msg))
            return
        user_id, _ = await self._get_account_identity_async(event)
        if self._is_event_user_blacklisted(event, user_id):
            await event.send(event.plain_result("抱歉，你已被禁止使用此功能 😔"))
            return
        session_id = event.unified_msg_origin
        if session_id in self.active_game_sessions:
            await event.send(event.plain_result("本局游戏还在进行中，结束后再切换题库服务器吧。"))
            return
        current = self._server_for_session(session_id)
        if current == server:
            await event.send(event.plain_result(f"当前题库已经是{SERVER_LABELS[server]}题库了。"))
            return
        self.server_prefs[session_id] = server
        await asyncio.to_thread(self._save_server_prefs)
        count = len(self._get_pool_for_session(session_id, server=server))
        version = self.master_data.get_version(server)
        await event.send(
            event.plain_result(
                f"已切换为{SERVER_BADGES[server]}（共 {count} 首，版本 {version}），下一局生效。"
            )
        )

    @staticmethod
    def _get_event_platform_name(event: AstrMessageEvent) -> str:
        getter = getattr(event, "get_platform_name", None)
        try:
            platform_name = getter() if callable(getter) else DEFAULT_PLATFORM_NAME
        except Exception:
            platform_name = DEFAULT_PLATFORM_NAME
        name = str(platform_name or DEFAULT_PLATFORM_NAME).strip().lower()
        if name in OFFICIAL_PLATFORM_NAMES:
            return OFFICIAL_PLATFORM_NAME
        return name

    def _is_qq_official_event(self, event: AstrMessageEvent) -> bool:
        return self._get_event_platform_name(event) == OFFICIAL_PLATFORM_NAME

    def _is_bound_qq_sender(self, event: AstrMessageEvent, user_id: str) -> bool:
        """判断官机事件是否已被中央绑定插件替换为绑定 QQ（openid 大小写不敏感）。"""
        openid = self._get_event_openid(event)
        if openid:
            return openid.casefold() != str(user_id).strip().casefold()
        return self.db.count_qq_bindings(user_id) > 0

    async def _is_bound_qq_sender_async(self, event: AstrMessageEvent, user_id: str) -> bool:
        openid = self._get_event_openid(event)
        if openid:
            return openid.casefold() != str(user_id).strip().casefold()
        return await asyncio.to_thread(self.db.count_qq_bindings, user_id) > 0

    def _get_account_identity(self, event: AstrMessageEvent) -> tuple[str, str]:
        platform_name = self._get_event_platform_name(event)
        raw_user_id = str(event.get_sender_id())
        if platform_name == OFFICIAL_PLATFORM_NAME and self._is_bound_qq_sender(
            event, raw_user_id
        ):
            return raw_user_id, DEFAULT_PLATFORM_NAME
        resolved_user_id = self.db.resolve_user_id(platform_name, raw_user_id)
        if resolved_user_id != raw_user_id:
            return str(resolved_user_id), DEFAULT_PLATFORM_NAME
        return raw_user_id, platform_name

    async def _get_account_identity_async(self, event: AstrMessageEvent) -> tuple[str, str]:
        """异步解析账号身份，避免在事件循环上直接执行 SQLite 查询。"""
        platform_name = self._get_event_platform_name(event)
        raw_user_id = str(event.get_sender_id())
        if platform_name == OFFICIAL_PLATFORM_NAME and await self._is_bound_qq_sender_async(
            event, raw_user_id
        ):
            return raw_user_id, DEFAULT_PLATFORM_NAME
        if platform_name not in OFFICIAL_PLATFORM_NAMES:
            return raw_user_id, platform_name
        resolved_user_id = await asyncio.to_thread(
            self.db.resolve_user_id, platform_name, raw_user_id
        )
        if resolved_user_id != raw_user_id:
            return str(resolved_user_id), DEFAULT_PLATFORM_NAME
        return raw_user_id, platform_name

    @staticmethod
    def _get_event_openid(event: AstrMessageEvent) -> str:
        """per_user_replace 下官机原始 openid 只存在 event.extra 里。"""
        getter = getattr(event, "get_extra", None)
        if callable(getter):
            try:
                return str(getter("mzkbot_openid") or "").strip()
            except Exception:
                return ""
        return ""

    def _is_event_user_blacklisted(self, event: AstrMessageEvent, canonical_user_id: Optional[str] = None) -> bool:
        # per_user_replace 之后 sender 是绑定 QQ，原始 openid 只在 extra 里，
        # 黑名单里写 openid 时必须一起查且做大小写归一化，否则拉黑无效。
        candidate_ids = {str(event.get_sender_id()).strip().casefold()}
        if canonical_user_id is not None:
            candidate_ids.add(str(canonical_user_id).strip().casefold())
        openid = self._get_event_openid(event)
        if openid:
            candidate_ids.add(openid.strip().casefold())
        return any(cid and self._is_user_blacklisted(cid) for cid in candidate_ids)

    def _ensure_directories(self):
        """确保必要的目录存在"""
        os.makedirs(self.lyrics_dir, exist_ok=True)
        os.makedirs(self.jacket_cache_dir, exist_ok=True)
        os.makedirs(self.output_dir, exist_ok=True)
        os.makedirs(self.local_data_dir, exist_ok=True)
    
    async def _initialize_data(self):
        """初始化数据（将歌词目录扫描移出事件循环）"""
        try:
            song_manager = await asyncio.to_thread(
                LocalSongManager,
                self.lyrics_dir,
                self.data_manager,
                self.cloud_jacket_loader,
            )
            if self._stopping:
                return
            self.song_manager = song_manager
            logger.info(
                f"Data initialization complete. "
                f"{len(self.data_manager.cn_map)} translations, "
                f"{len(self.song_manager.songs)} local songs"
            )
            self.data_initialized = True
        except (IOError, OSError, ValueError, KeyError) as e:
            logger.error(f"Failed to initialize data: {e}")
    
    def _cleanup_output_dir(self):
        """清理旧输出图片"""
        if not self.output_dir.exists():
            return
        
        now = time.time()
        try:
            for file_path in self.output_dir.iterdir():
                try:
                    if file_path.is_file() and (now - file_path.stat().st_mtime) > Config.MAX_AGE_SECONDS:
                        file_path.unlink(missing_ok=True)
                except OSError as e:
                    logger.debug(f"Cleanup single file skipped ({file_path}): {e}")
        except OSError as e:
            logger.error(f"Cleanup error: {e}")
    
    async def _periodic_cleanup(self):
        """定期清理任务"""
        while not self._stopping:
            await asyncio.sleep(Config.CLEANUP_INTERVAL)
            if self._stopping:
                break
            await asyncio.to_thread(self._cleanup_output_dir)
    
    def _is_group_allowed(self, event: AstrMessageEvent) -> bool:
        """检查群组是否在白名单中"""
        whitelist = {str(x).strip() for x in self.config.get("group_whitelist", []) if str(x).strip()}
        if not whitelist:
            return True
        group_id = event.get_group_id()
        return bool(group_id and str(group_id).strip() in whitelist)

    def _get_whitelist_reject_message(self) -> Optional[str]:
        """获取白名单拒绝提示信息"""
        msg = self.config.get("whitelist_reject_message", "")
        if msg and msg.strip():
            return msg.strip()
        return None
    
    def _is_user_blacklisted(self, user_id: str) -> bool:
        """检查用户是否在黑名单中（大小写不敏感，兼容 openid）。"""
        target = str(user_id).strip().casefold()
        if not target:
            return False
        blacklist = {str(x).strip().casefold() for x in self.config.get("blacklist", []) if str(x).strip()}
        return target in blacklist
    
    def _is_super_user(self, user_id: str) -> bool:
        """检查是否为超级用户（大小写不敏感，兼容 openid）。"""
        target = str(user_id).strip().casefold()
        if not target:
            return False
        super_users = {str(x).strip().casefold() for x in self.config.get("super_users", []) if str(x).strip()}
        if not super_users:
            return False
        return target in super_users

    def _is_event_super_user(self, event: AstrMessageEvent) -> bool:
        """超级用户判定：绑定 QQ、规范化 ID、原始 openid 任一命中即可。"""
        candidate_ids = {str(event.get_sender_id()).strip().casefold(), self._get_event_openid(event).strip().casefold()}
        canonical_user_id, _ = self._get_account_identity(event)
        candidate_ids.add(str(canonical_user_id).strip().casefold())
        return any(cid and self._is_super_user(cid) for cid in candidate_ids)

    async def _is_event_super_user_async(self, event: AstrMessageEvent) -> bool:
        candidate_ids = {str(event.get_sender_id()).strip().casefold(), self._get_event_openid(event).strip().casefold()}
        canonical_user_id, _ = await self._get_account_identity_async(event)
        candidate_ids.add(str(canonical_user_id).strip().casefold())
        return any(cid and self._is_super_user(cid) for cid in candidate_ids)
    
    def _get_cooldown_remaining(self, session_id: str) -> float:
        """获取冷却剩余时间"""
        cooldown = self.config.get("game_cooldown_seconds", Config.DEFAULT_COOLDOWN)
        last_end_time = self.last_game_end_time.get(session_id, 0)
        return max(0, cooldown - (time.time() - last_end_time))
    
    async def _get_session_lock(self, session_id: str) -> asyncio.Lock:
        """线程安全地获取会话锁（从不弹出正在使用/被等待的锁）。"""
        async with self._lock_creation_lock:
            lock = self.session_locks.get(session_id)
            if lock is None:
                lock = asyncio.Lock()
                self.session_locks[session_id] = lock
            return lock

    async def _maybe_cleanup_session_lock(self, session_id: str) -> None:
        """仅在锁空闲且无活跃/自动会话且无等待协程时释放锁，避免破坏互斥性。"""
        async with self._lock_creation_lock:
            if session_id in self.active_game_sessions or session_id in self.auto_sessions:
                return
            lock = self.session_locks.get(session_id)
            if lock is None or lock.locked():
                return
            waiters = getattr(lock, "_waiters", None)
            if waiters and any(not w.cancelled() for w in waiters):
                return
            self.session_locks.pop(session_id, None)
    
    async def _record_game_result(
        self,
        user_id: str,
        user_name: str,
        score: int,
        correct: bool,
        platform_name: str,
    ) -> None:
        await asyncio.to_thread(
            self.db.update_user_game_result,
            user_id,
            user_name,
            score,
            correct,
            platform_name,
        )

    def start_new_game(self, pool: Optional[List[SongInfo]] = None) -> Optional[GameData]:
        """开始新游戏（可指定题库曲池，默认全部本地歌曲）"""
        if not self.song_manager:
            logger.error("Song manager not initialized")
            return None

        for _ in range(Config.DEFAULT_MAX_ATTEMPTS):
            correct_song = self.song_manager.get_random_song(pool)
            if not correct_song:
                logger.error("No songs available for game")
                return None

            lyrics = LrcParser.parse(correct_song.lrc_path)
            if not lyrics:
                logger.warning(f"Failed to parse lyrics for song: {correct_song.display_name}, retrying...")
                continue

            lyrics_snippet = self._extract_random_lyrics(lyrics, Config.LYRICS_LINES_COUNT)
            options = self.song_manager.get_random_options(correct_song, songs=pool)
            correct_index = options.index(correct_song)
            
            return GameData(
                correct_song=correct_song,
                lyrics_snippet=lyrics_snippet,
                options=options,
                correct_index=correct_index
            )
        
        logger.error("Failed to start game after multiple attempts")
        return None
    
    def _extract_random_lyrics(self, lyrics: List[str], count: int) -> List[str]:
        """
        随机选取连续的歌词行
        
        Args:
            lyrics: 歌词列表
            count: 需要选取的行数
            
        Returns:
            连续的歌词行列表
        """
        if not lyrics:
            return []
        
        if len(lyrics) <= count:
            return lyrics
        
        max_start = len(lyrics) - count
        # 歌词按「原文/译文」成对排列（_lyrics_pairs 从 0 开始两两分组），
        # 起点必须是偶数，否则图片上会把译文当原文、原文当译文。
        start_index = random.randrange(0, max_start + 1, 2)

        return lyrics[start_index:start_index + count]
    
    async def _wait_for_round_answers(
        self,
        event: AstrMessageEvent,
        session_id: str,
        game_session: GameSession,
        timeout_seconds: float,
        max_attempts_per_player: int,
        max_attempts_total: int,
        reward_valid_time: float,
    ) -> dict:
        """运行单轮答题 waiter，隔离闭包变量并保证奖励计时任务在结束时被取消。"""
        option_count = len(game_session.game_data.options)
        correct_index = game_session.game_data.correct_index + 1

        answered_correctly = False
        final_answer_user_id = None
        final_answer_user_name = None
        final_answer_platform_name = None
        final_answer_index = None
        all_answers_history: List[dict] = []
        winners_list: List[dict] = []
        first_correct_time: Optional[float] = None
        quit_ended_round = False
        reward_task: Optional[asyncio.Task] = None

        @session_waiter(timeout=timeout_seconds)
        async def answer_waiter(controller: SessionController, answer_event: AstrMessageEvent):
            nonlocal answered_correctly, final_answer_user_id, final_answer_user_name
            nonlocal final_answer_platform_name, final_answer_index
            nonlocal first_correct_time, quit_ended_round, reward_task

            answer_user_id, answer_platform_name = await self._get_account_identity_async(answer_event)
            if self._is_event_user_blacklisted(answer_event, answer_user_id):
                return
            answer_text = _strip_optional_prefix(answer_event.message_str or "")

            # 仅退出本局：支持「仅退出本局」、「退出本局」；若非自动模式，发送「退出」也视为退出本局
            if answer_text in ("仅退出本局", "退出本局") or (
                answer_text == "退出" and session_id not in self.auto_sessions
            ):
                quit_ended_round = True
                controller.stop()
                return

            # 退出自动模式：任何时候可触发，本局继续、自动模式停止
            if answer_text in ("退出自动模式", "退出") and session_id in self.auto_sessions:
                self.auto_sessions.discard(session_id)
                if session_id in self.auto_stop_events:
                    self.auto_stop_events[session_id].set()
                try:
                    await answer_event.send(
                        answer_event.plain_result("已退出自动模式，本局结束后将不再自动开局。")
                    )
                except Exception as e:
                    logger.warning(f"发送退出自动模式确认失败: {e}")
                return

            if not (answer_text.isascii() and answer_text.isdigit()):
                return

            selected_num = int(answer_text)
            if not (1 <= selected_num <= option_count):
                return

            answer_key = (answer_user_id, answer_platform_name)
            player_current_attempts = game_session.player_attempts.get(answer_key, 0)
            if player_current_attempts >= max_attempts_per_player:
                return

            # 尚未有人答对时才按全局作答次数上限提前结束；奖励窗口期间放行后续玩家抢答
            if not answered_correctly and game_session.total_attempts >= max_attempts_total:
                controller.stop()
                return

            game_session.total_attempts += 1
            game_session.player_attempts[answer_key] = player_current_attempts + 1

            all_answers_history.append({
                'user_id': answer_user_id,
                'platform_name': answer_platform_name,
                'user_name': answer_event.get_sender_name(),
                'selected_num': selected_num,
                'attempt_number': game_session.total_attempts,
            })

            if selected_num == correct_index:
                current_time = time.time()

                if not answered_correctly:
                    answered_correctly = True
                    final_answer_user_id = answer_user_id
                    final_answer_user_name = answer_event.get_sender_name()
                    final_answer_platform_name = answer_platform_name
                    final_answer_index = selected_num
                    first_correct_time = current_time
                    winners_list.append({
                        'user_id': answer_user_id,
                        'platform_name': answer_platform_name,
                        'user_name': answer_event.get_sender_name(),
                        'answer_time': current_time,
                        'is_first': True,
                    })

                    if reward_valid_time > 0:
                        logger.info(
                            f"[歌词猜曲] 第一个答对者: {final_answer_user_name}，启动{reward_valid_time}秒奖励有效时间"
                        )

                        async def stop_after_delay():
                            await asyncio.sleep(reward_valid_time)
                            controller.stop()

                        reward_task = self._track_task(asyncio.create_task(stop_after_delay()))
                    else:
                        controller.stop()
                else:
                    time_since_first_correct = current_time - (first_correct_time or current_time)
                    if reward_valid_time > 0 and time_since_first_correct <= reward_valid_time:
                        if not any(
                            w['user_id'] == answer_user_id
                            and w.get('platform_name') == answer_platform_name
                            for w in winners_list
                        ):
                            winners_list.append({
                                'user_id': answer_user_id,
                                'platform_name': answer_platform_name,
                                'user_name': answer_event.get_sender_name(),
                                'answer_time': current_time,
                                'is_first': False,
                            })
                            logger.info(
                                f"[歌词猜曲] 奖励有效时间内额外答对: {answer_event.get_sender_name()} (+{time_since_first_correct:.2f}s)"
                            )
            elif not answered_correctly and game_session.total_attempts >= max_attempts_total:
                controller.stop()

        try:
            await answer_waiter(event, session_filter=NonAnswerSkipFilter(max_option=option_count))
        except (TimeoutError, asyncio.TimeoutError):
            game_session.game_ended_by_timeout = True
        except asyncio.CancelledError:
            raise
        except Exception as e:
            logger.error(f"[歌词猜曲] 答题等待器异常: {e}", exc_info=True)
        finally:
            if reward_task is not None and not reward_task.done():
                reward_task.cancel()
                try:
                    await reward_task
                except (asyncio.CancelledError, Exception):
                    pass

        return {
            "answered_correctly": answered_correctly,
            "final_answer_user_id": final_answer_user_id,
            "final_answer_user_name": final_answer_user_name,
            "final_answer_platform_name": final_answer_platform_name,
            "final_answer_index": final_answer_index,
            "all_answers_history": all_answers_history,
            "winners_list": winners_list,
            "quit_ended_round": quit_ended_round,
        }

    async def _run_game_impl(self, event: AstrMessageEvent, auto_mode: bool = False):
        """歌词猜曲游戏核心逻辑"""
        if self._stopping:
            return
        if not self.data_initialized:
            yield event.plain_result("数据正在初始化中，请稍后再试...")
            return

        if not self._is_group_allowed(event):
            reject_msg = self._get_whitelist_reject_message()
            if reject_msg:
                yield event.plain_result(reject_msg)
            return
        
        user_id, platform_name = await self._get_account_identity_async(event)
        if self._is_event_user_blacklisted(event, user_id):
            yield event.plain_result("抱歉，你已被禁止使用此功能 😔")
            return
        
        session_id = event.unified_msg_origin
        is_official_round = self._get_event_platform_name(event) == OFFICIAL_PLATFORM_NAME
        first_round = True
        no_answer_streak = 0
        
        try:
            while not self._stopping:
                session_lock = await self._get_session_lock(session_id)
                
                async with session_lock:
                    if self._stopping:
                        break
                    if session_id in self.active_game_sessions:
                        if first_round:
                            yield event.plain_result("当前已经有一个游戏在进行中啦~ 等它结束后再来玩吧！")
                            return
                        yield event.plain_result("检测到有人开始了新游戏，自动模式已停止。")
                        break
                    if not auto_mode and session_id in self.auto_sessions:
                        yield event.plain_result("当前已经有一个自动模式在进行中啦~ 等它结束后再来玩吧！")
                        return
                    if not first_round and (not auto_mode or session_id not in self.auto_sessions):
                        break
                    
                    # 冷却检查：自动模式下跳过（每轮之间由自动模式自己控制间隔）
                    if not auto_mode or first_round:
                        cooldown_remaining = self._get_cooldown_remaining(session_id)
                        if cooldown_remaining > 0:
                            time_display = f"{cooldown_remaining:.1f}" if cooldown_remaining < 1 else str(int(cooldown_remaining))
                            yield event.plain_result(f"让我们休息一下吧！{time_display}秒后再来玩哦~ 😊")
                            return
                    
                    daily_limit = int(self.config.get("daily_play_limit", Config.DEFAULT_DAILY_LIMIT))
                    if not await asyncio.to_thread(
                        self.db.can_play_today, user_id, daily_limit, platform_name
                    ):
                        if auto_mode:
                            yield event.plain_result(f"今天的游戏次数已经用完啦~ 自动模式已停止！每天最多可以玩{daily_limit}次哦~ ✨")
                            break
                        yield event.plain_result(f"今天的游戏次数已经用完啦~ 明天再来玩吧！每天最多可以玩{daily_limit}次哦~ ✨")
                        return
                    
                    self.active_game_sessions.add(session_id)
                
                answered_correctly = False
                all_answers_history: List[dict] = []
                round_send_failed = False

                try:
                    round_server = self._server_for_session(session_id)
                    pool = self._get_pool_for_session(session_id, server=round_server)
                    game_data = await asyncio.to_thread(self.start_new_game, pool)
                    if not game_data:
                        yield event.plain_result("开始游戏失败，可能存在歌词文件损坏或格式不正确，请联系管理员检查日志。")
                        break
                    
                    max_attempts_per_player = max(1, int(self.config.get("max_attempts_per_player", 1)))
                    max_attempts_total = max(1, int(self.config.get("max_attempts_total", 5)))
                    lyrics_display_mode = str(self.config.get("lyrics_display_mode", "image")).lower()
                    
                    if lyrics_display_mode not in ("image", "text"):
                        logger.warning(f"Invalid lyrics_display_mode '{lyrics_display_mode}', defaulting to 'image'")
                        lyrics_display_mode = "image"
                    
                    async def load_single_jacket(opt: SongInfo, server: str = round_server) -> Optional[str]:
                        """直接复用曲绘磁盘缓存，避免每局额外重编码 10 张临时 PNG。"""
                        cached_path = await self.song_manager.ensure_jacket_cached_async(
                            opt, server
                        )
                        return str(cached_path) if cached_path else None
                    
                    jacket_tasks = [load_single_jacket(opt) for opt in game_data.options]
                    try:
                        raw_jacket_paths = await asyncio.wait_for(
                            asyncio.gather(*jacket_tasks, return_exceptions=True),
                            timeout=25.0,
                        )
                    except (TimeoutError, asyncio.TimeoutError):
                        logger.warning("[歌词猜曲] 曲绘并发加载超时，将使用无封面占位继续生成选项图。")
                        raw_jacket_paths = [None] * len(game_data.options)
                    jacket_paths = [
                        p if isinstance(p, str) else None for p in raw_jacket_paths
                    ]
                    
                    options_with_images = [
                        (i + 1, opt.cn_title, opt.original_name, jacket_paths[i])
                        for i, opt in enumerate(game_data.options)
                    ]
                    
                    options_img = await asyncio.to_thread(
                        self.image_generator.create_options_image, options_with_images
                    )
                    if not options_img:
                        yield event.plain_result("生成选项图片时出错，请稍后再试。")
                        break
                    
                    try:
                        options_img_path = await asyncio.to_thread(
                            self.image_generator.save_image, options_img, self.output_dir, "options"
                        )
                    finally:
                        options_img.close()
                    
                    if not options_img_path:
                        yield event.plain_result("保存图片时出错，请稍后再试。")
                        break
                    
                    lyrics_img_path: Optional[str] = None
                    if lyrics_display_mode == "image":
                        lyrics_img = await asyncio.to_thread(
                            self.image_generator.create_lyrics_image, game_data.lyrics_snippet
                        )
                        if not lyrics_img:
                            yield event.plain_result("生成歌词图片时出错，请稍后再试。")
                            break
                        try:
                            lyrics_img_path = await asyncio.to_thread(
                                self.image_generator.save_image, lyrics_img, self.output_dir, "lyrics"
                            )
                        finally:
                            lyrics_img.close()
                        if not lyrics_img_path:
                            yield event.plain_result("保存图片时出错，请稍后再试。")
                            break

                    daily_limit = int(self.config.get("daily_play_limit", Config.DEFAULT_DAILY_LIMIT))
                    consumed = await asyncio.to_thread(
                        self.db.consume_daily_play,
                        user_id,
                        event.get_sender_name(),
                        daily_limit,
                        platform_name,
                    )
                    if not consumed:
                        if auto_mode:
                            yield event.plain_result(f"今天的游戏次数已经用完啦~ 自动模式已停止！每天最多可以玩{daily_limit}次哦~ ✨")
                        else:
                            yield event.plain_result(f"今天的游戏次数已经用完啦~ 明天再来玩吧！每天最多可以玩{daily_limit}次哦~ ✨")
                        break

                    correct_display_name = self.song_manager.get_display_name(game_data.correct_song)
                    logger.info(f"[歌词猜曲插件] 新游戏开始. 答案: {correct_display_name}, 模式: {lyrics_display_mode}, 自动模式: {auto_mode}")
                    
                    game_session = GameSession(game_data=game_data)
                    self.game_sessions[session_id] = game_session
                    
                    timeout_seconds = max(5, int(self.config.get("answer_timeout", Config.DEFAULT_TIMEOUT)))
                    option_count = len(game_data.options)
                    
                    intro_tail = (
                        f"每位玩家最多可回答{max_attempts_per_player}次，全局共{max_attempts_total}次机会\n\n"
                    )
                    in_auto_mode = session_id in self.auto_sessions
                    official_self_id = self._get_official_connect_id(event) if is_official_round else ""
                    if is_official_round:
                        if in_auto_mode:
                            quit_tail = (
                                "\n"
                                + self._build_connect_link(" ", official_self_id, show="点击回答")
                                + "  "
                                + self._build_connect_link("退出本局", official_self_id)
                                + "  "
                                + self._build_connect_link("退出自动模式", official_self_id)
                            )
                        else:
                            quit_tail = (
                                "\n"
                                + self._build_connect_link(" ", official_self_id, show="点击回答")
                                + "  "
                                + self._build_connect_link("退出本局", official_self_id)
                            )
                    elif in_auto_mode:
                        quit_tail = "\n发送「退出」可结束自动模式，发送「退出本局」可提前结束这一局。"
                    else:
                        quit_tail = "\n发送「退出本局」可提前结束这一局。"

                    if lyrics_display_mode == "text":
                        lyrics_text = "\n".join(game_data.lyrics_snippet)
                        intro_text = (
                            f"请在{timeout_seconds}秒内输入数字(1-{option_count})选择正确答案~\n"
                            f"{intro_tail}"
                            f"【歌词片段】\n{lyrics_text}\n\n"
                            f"{quit_tail}"
                        )
                    else:
                        intro_text = (
                            f"请在{timeout_seconds}秒内输入数字(1-{option_count})选择正确答案~\n"
                            f"{intro_tail}"
                            f"歌词片段：\n"
                            f"{quit_tail}"
                        )

                    if is_official_round:
                        try:
                            await self._send_markdown_text(event, intro_text)
                        except Exception as e:
                            logger.error(f"发送开局消息失败: {e}", exc_info=True)
                            await asyncio.to_thread(self.db.refund_daily_play, user_id, platform_name)
                            round_send_failed = True
                            yield event.plain_result("发送开局消息时出错，游戏中断。")
                            break
                        if lyrics_display_mode == "text":
                            yield event.chain_result([Comp.Image(file=options_img_path)])
                        else:
                            yield event.chain_result([
                                Comp.Image(file=lyrics_img_path),
                                Comp.Image(file=options_img_path),
                            ])
                    elif lyrics_display_mode == "text":
                        yield event.chain_result([
                            Comp.Plain(intro_text),
                            Comp.Image(file=options_img_path),
                        ])
                    else:
                        yield event.chain_result([
                            Comp.Plain(intro_text),
                            Comp.Image(file=lyrics_img_path),
                            Comp.Image(file=options_img_path),
                        ])

                    reward_valid_time = max(0, int(self.config.get("reward_valid_time", 0)))
                    logger.info(f"[歌词猜曲] 奖励有效时间配置: {reward_valid_time}秒")

                    outcome = await self._wait_for_round_answers(
                        event=event,
                        session_id=session_id,
                        game_session=game_session,
                        timeout_seconds=timeout_seconds,
                        max_attempts_per_player=max_attempts_per_player,
                        max_attempts_total=max_attempts_total,
                        reward_valid_time=reward_valid_time,
                    )
                    answered_correctly = outcome["answered_correctly"]
                    final_answer_user_id = outcome["final_answer_user_id"]
                    final_answer_user_name = outcome["final_answer_user_name"]
                    final_answer_platform_name = outcome["final_answer_platform_name"]
                    all_answers_history = outcome["all_answers_history"]
                    winners_list = outcome["winners_list"]
                    quit_ended_round = outcome["quit_ended_round"]

                    self.last_game_end_time[session_id] = time.time()
                    
                    correct_name = self.song_manager.get_display_name(game_session.game_data.correct_song)
                    correct_index = game_session.game_data.correct_index + 1
                    
                    if game_session.game_ended_by_timeout and not answered_correctly:
                        result_text = f"⏰ 时间到！正确答案是 [{correct_index}] {correct_name}"
                        for answer_record in all_answers_history:
                            await self._record_game_result(
                                answer_record['user_id'],
                                answer_record['user_name'],
                                0,
                                correct=False,
                                platform_name=answer_record['platform_name'],
                            )
                    elif answered_correctly:
                        if len(winners_list) == 1:
                            result_text = (
                                f"🎉 {final_answer_user_name} 答对了！获得1分！\n"
                                f"正确答案是 [{correct_index}] {correct_name}\n"
                            )
                            await self._record_game_result(
                                final_answer_user_id,
                                final_answer_user_name,
                                1,
                                correct=True,
                                platform_name=final_answer_platform_name,
                            )
                            
                            for answer_record in all_answers_history:
                                if (
                                    answer_record['user_id'], answer_record['platform_name']
                                ) != (
                                    final_answer_user_id, final_answer_platform_name
                                ) or answer_record['selected_num'] != correct_index:
                                    await self._record_game_result(
                                        answer_record['user_id'], 
                                        answer_record['user_name'], 
                                        0, 
                                        correct=False,
                                        platform_name=answer_record['platform_name'],
                                    )
                        else:
                            winner_names = [w['user_name'] for w in winners_list]
                            result_text = (
                                f"🎉 恭喜以下玩家答对！每人获得1分！\n"
                                f"{'、'.join(winner_names)}\n\n"
                                f"正确答案是 [{correct_index}] {correct_name}"
                            )
                            
                            for winner in winners_list:
                                await self._record_game_result(
                                    winner['user_id'],
                                    winner['user_name'],
                                    1,
                                    correct=True,
                                    platform_name=winner['platform_name'],
                                )
                            
                            for answer_record in all_answers_history:
                                winner_correct_record = (
                                    answer_record.get('selected_num') == correct_index
                                    and any(
                                        w['user_id'] == answer_record['user_id']
                                        and w.get('platform_name') == answer_record['platform_name']
                                        for w in winners_list
                                    )
                                )
                                if not winner_correct_record:
                                    await self._record_game_result(
                                        answer_record['user_id'],
                                        answer_record['user_name'],
                                        0,
                                        correct=False,
                                        platform_name=answer_record['platform_name'],
                                    )
                    elif quit_ended_round:
                        result_text = (
                            f"本局已结束（仅退出本局）\n"
                            f"正确答案是 [{correct_index}] {correct_name}\n"
                        )
                        for answer_record in all_answers_history:
                            await self._record_game_result(
                                answer_record['user_id'],
                                answer_record['user_name'],
                                0,
                                correct=False,
                                platform_name=answer_record['platform_name'],
                            )
                    else:
                        result_text = (
                            f"⚠️ 作答次数已全部用尽！\n"
                            f"正确答案是 [{correct_index}] {correct_name}\n"
                        )
                        for answer_record in all_answers_history:
                            await self._record_game_result(
                                answer_record['user_id'],
                                answer_record['user_name'],
                                0,
                                correct=False,
                                platform_name=answer_record['platform_name'],
                            )

                    if session_id in self.auto_sessions:
                        # 自动模式：只显示结果与歌名，随后自动开始下一局，不出现 markdown 按钮
                        yield event.plain_result(result_text)
                    else:
                        result_text += "\n" + "\n".join(
                            self._build_server_footer(event, round_server)
                        )
                        if is_official_round:
                            try:
                                await self._send_markdown_text(event, result_text)
                            except Exception as e:
                                logger.error(f"发送官机结算消息失败: {e}", exc_info=True)
                                round_send_failed = True
                        else:
                            yield event.plain_result(result_text)
                    
                    try:
                        correct_jacket_path = await asyncio.wait_for(
                            self.song_manager.ensure_jacket_cached_async(
                                game_session.game_data.correct_song,
                                round_server,
                            ),
                            timeout=12.0,
                        )
                        if correct_jacket_path:
                            yield event.image_result(str(correct_jacket_path))
                    except Exception as e:
                        logger.warning(f"加载或发送正确答案曲绘失败: {e}")
                
                finally:
                    self.active_game_sessions.discard(session_id)
                    self.game_sessions.pop(session_id, None)

                # 判断是否继续自动模式
                if not auto_mode or round_send_failed or self._stopping:
                    break
                
                if session_id not in self.auto_sessions:
                    break

                # 更新连续无人作答计数：只要本局有人作答（无论对错）就不算无人作答
                if answered_correctly or all_answers_history:
                    no_answer_streak = 0
                else:
                    no_answer_streak += 1

                if no_answer_streak >= 3:
                    yield event.plain_result("连续3局无人作答，自动模式已停止。")
                    break
                
                yield event.plain_result("本局结束，3秒后自动开始下一局…发送「退出自动模式」可停止")
                
                if session_id not in self.auto_stop_events:
                    self.auto_stop_events[session_id] = asyncio.Event()
                
                try:
                    await asyncio.wait_for(self.auto_stop_events[session_id].wait(), timeout=3.0)
                    # 收到退出信号
                    break
                except (TimeoutError, asyncio.TimeoutError):
                    pass
                
                first_round = False
        finally:
            if auto_mode:
                self.auto_sessions.discard(session_id)
                self.auto_stop_events.pop(session_id, None)
            await self._maybe_cleanup_session_lock(session_id)

    @_command("歌词猜曲", alias={"pjsk歌词猜曲", "猜歌词", "歌词识曲", "歌词猜歌", "/歌词猜曲", "/pjsk歌词猜曲", "/猜歌词", "/歌词识曲", "/歌词猜歌"})
    async def start_guess_lyrics(self, event: AstrMessageEvent):
        """开始歌词猜曲游戏"""
        async with aclosing(self._run_game_impl(event, auto_mode=False)) as gen:
            async for result in gen:
                yield result
    
    @_command("自动歌词猜曲", alias={"pjsk自动歌词猜曲", "自动猜歌词", "/自动歌词猜曲", "/pjsk自动歌词猜曲", "/自动猜歌词"})
    async def start_auto_guess_lyrics(self, event: AstrMessageEvent):
        """开始自动歌词猜曲模式"""
        if self._stopping:
            return
        if not self.data_initialized:
            yield event.plain_result("数据正在初始化中，请稍后再试...")
            return

        if not self._is_group_allowed(event):
            reject_msg = self._get_whitelist_reject_message()
            if reject_msg:
                yield event.plain_result(reject_msg)
            return
        
        user_id, platform_name = await self._get_account_identity_async(event)
        if self._is_event_user_blacklisted(event, user_id):
            yield event.plain_result("抱歉，你已被禁止使用此功能 😔")
            return
        
        session_id = event.unified_msg_origin
        
        session_lock = await self._get_session_lock(session_id)
        async with session_lock:
            if session_id in self.active_game_sessions or session_id in self.auto_sessions:
                yield event.plain_result("当前已经有一个游戏或自动模式在进行中啦~")
                return
            cooldown_remaining = self._get_cooldown_remaining(session_id)
            if cooldown_remaining > 0:
                time_display = f"{cooldown_remaining:.1f}" if cooldown_remaining < 1 else str(int(cooldown_remaining))
                yield event.plain_result(f"让我们休息一下吧！{time_display}秒后再来玩哦~ 😊")
                return
            daily_limit = int(self.config.get("daily_play_limit", Config.DEFAULT_DAILY_LIMIT))
            if not await asyncio.to_thread(
                self.db.can_play_today, user_id, daily_limit, platform_name
            ):
                yield event.plain_result(f"今天的游戏次数已经用完啦~ 明天再来玩吧！每天最多可以玩{daily_limit}次哦~ ✨")
                return
            self.auto_sessions.add(session_id)
            self.auto_stop_events[session_id] = asyncio.Event()
        
        try:
            yield event.plain_result("🎮 自动歌词猜曲模式已开启！每局结束后将自动开始下一局，发送「退出自动模式」可随时停止。")
            async with aclosing(self._run_game_impl(event, auto_mode=True)) as gen:
                async for result in gen:
                    yield result
        finally:
            self.auto_sessions.discard(session_id)
            self.auto_stop_events.pop(session_id, None)
            await self._maybe_cleanup_session_lock(session_id)

    @_command("退出自动模式", alias={"退出", "/退出自动模式", "/退出"})
    async def quit_auto_mode(self, event: AstrMessageEvent):
        """退出自动歌词猜曲模式（本局进行中时由对局等待器处理）"""
        session_id = event.unified_msg_origin
        if session_id not in self.auto_sessions or session_id in self.active_game_sessions:
            return
        user_id, _ = await self._get_account_identity_async(event)
        if self._is_event_user_blacklisted(event, user_id):
            return
        if session_id not in self.auto_sessions or session_id in self.active_game_sessions:
            return
        
        self.auto_sessions.discard(session_id)
        if session_id in self.auto_stop_events:
            self.auto_stop_events[session_id].set()
        yield event.plain_result("已退出自动歌词猜曲模式。")
    
    @_command("歌词猜曲切换国服题库", alias={"歌词猜曲切换国服", "/歌词猜曲切换国服题库", "/歌词猜曲切换国服"})
    async def switch_to_sc(self, event: AstrMessageEvent):
        """切换为国服题库。"""
        await self._switch_server(event, SERVER_SC)

    @_command("歌词猜曲切换日服题库", alias={"歌词猜曲切换日服", "/歌词猜曲切换日服题库", "/歌词猜曲切换日服"})
    async def switch_to_jp(self, event: AstrMessageEvent):
        """切换为日服题库。"""
        await self._switch_server(event, SERVER_JP)

    @_command("歌词猜曲帮助", alias={"/歌词猜曲帮助"})
    async def show_help(self, event: AstrMessageEvent):
        """显示帮助信息"""
        if not self._is_group_allowed(event):
            reject_msg = self._get_whitelist_reject_message()
            if reject_msg:
                yield event.plain_result(reject_msg)
            return
        
        max_attempts_per_player = self.config.get("max_attempts_per_player", 1)
        max_attempts_total = self.config.get("max_attempts_total", 5)
        lyrics_display_mode = str(self.config.get("lyrics_display_mode", "image")).lower()
        
        help_text = (
            "🎵 PJSK 歌词猜曲指南 🎵\n\n"
            "【游戏指令】\n"
            "歌词猜曲 - 随机一首歌曲，展示歌词片段，猜出歌名！\n"
            "自动歌词猜曲 - 开启自动模式，每局结束后自动开始下一局\n"
            "歌词猜曲切换日服题库/歌词猜曲切换国服题库 - 切换题库服务器（下一局生效）\n"
            "歌词猜曲分数 - 查看自己的游戏数据统计\n"
            "歌词猜曲排行榜 - 查看总分排行榜\n"
            "绑定/解绑请使用中央命令：/绑定QQ 你的QQ号、/验证QQ 6位验证码、/解绑QQ。\n"
            "歌词猜曲自定义名称 [名称] - 设置你的个性化ID（不带参数可清除）\n\n"
            "【当前配置】\n"
            f"• 每位玩家每轮可作答: {max_attempts_per_player} 次\n"
            f"• 全局总作答次数: {max_attempts_total} 次\n"
            f"• 歌词展示模式: {'图片模式' if lyrics_display_mode == 'image' else '纯文本模式'}\n\n"
            "【管理员指令】\n"
            "刷新本地数据 - 重新加载本地翻译和别名数据\n\n"
            "【玩法说明】\n"
            "1. 发送「歌词猜曲」开始游戏，或发送「自动歌词猜曲」开启自动模式\n"
            "2. 系统随机选择一首歌曲并展示歌词片段\n"
            "3. 在限时内输入数字(1-10)选择正确答案\n"
            "4. 每位玩家有独立的作答次数限制，全局也有总次数限制\n"
            "5. 任一限制触发或有人答对时，本轮结束\n"
            "6. 答对获得1分，答错不计分但会消耗作答机会\n"
            "7. 自动模式下发送「退出自动模式」可随时停止自动开局"
        )
        yield event.plain_result(help_text)
    
    @_command("刷新本地数据", alias={"重载本地数据", "刷新数据", "/刷新本地数据", "/重载本地数据", "/刷新数据"})
    async def reload_local_data(self, event: AstrMessageEvent):
        """刷新本地数据"""
        if not self._is_group_allowed(event):
            reject_msg = self._get_whitelist_reject_message()
            if reject_msg:
                yield event.plain_result(reject_msg)
            return
        
        if not await self._is_event_super_user_async(event):
            yield event.plain_result("只有管理员才能使用此命令哦~")
            return
        
        yield event.plain_result("正在刷新本地数据，请稍候...")
        
        try:
            def _reload_sync():
                self.data_manager.reload_data()
                return LocalSongManager(
                    self.lyrics_dir,
                    self.data_manager,
                    self.cloud_jacket_loader,
                )

            self.song_manager = await asyncio.to_thread(_reload_sync)

            # master 题库已同步时，重新套用（保证刷新后仍是同步数据优先）
            if self.master_data.is_ready(SERVER_JP) or self.master_data.is_ready(SERVER_SC):
                await self._on_master_updated()

            yield event.plain_result(
                f"刷新完成！\n"
                f"本地歌曲: {len(self.song_manager.songs)}\n"
                f"中文翻译: {len(self.data_manager.cn_map)}\n"
                f"别名数据: {len(self.data_manager.aliases_map)}"
            )
        except (IOError, OSError, ValueError, KeyError) as e:
            logger.error(f"Failed to reload data: {e}")
            yield event.plain_result(f"刷新失败: {e}")
    
    @_command("歌词猜曲分数", alias={"pjsk歌词猜曲分数", "猜歌词分数", "歌词猜曲查分", "歌词猜曲个人分数", "/歌词猜曲分数", "/pjsk歌词猜曲分数", "/猜歌词分数", "/歌词猜曲查分", "/歌词猜曲个人分数"})
    async def show_user_score(self, event: AstrMessageEvent):
        """显示用户分数"""
        if not self._is_group_allowed(event):
            reject_msg = self._get_whitelist_reject_message()
            if reject_msg:
                yield event.plain_result(reject_msg)
            return
        
        raw_user_id = str(event.get_sender_id())
        user_id, platform_name = await self._get_account_identity_async(event)
        user_name = event.get_sender_name()
        raw_platform_name = self._get_event_platform_name(event)
        platform_display_name = {
            OFFICIAL_PLATFORM_NAME: "QQ官方机器人",
            DEFAULT_PLATFORM_NAME: "QQ个人号",
        }.get(raw_platform_name, raw_platform_name)
        identity_lines = [
            f"🌐 平台: {platform_display_name}",
        ]
        if platform_name == OFFICIAL_PLATFORM_NAME and user_id == raw_user_id:
            identity_lines.extend([
                "当前官方机器人账号尚未绑定QQ号。",
                "请先发送 /绑定QQ 你的QQ号，完成邮箱验证后再使用。",
            ])
        elif user_id != raw_user_id or (
            raw_platform_name == OFFICIAL_PLATFORM_NAME and platform_name == DEFAULT_PLATFORM_NAME
        ):
            identity_lines.append(f"🔗 统计账号: {user_id}")
        identity_text = "\n".join(identity_lines)

        user_data = await asyncio.to_thread(self.db.get_user_stats, user_id, platform_name)
        if not user_data:
            yield event.plain_result(
                f"{identity_text}\n\n"
                f"{user_name}，你还没有参与过歌词猜曲游戏哦！快来一起玩呀~ 🎮"
            )
            return
        
        score = int(user_data[0] or 0)
        attempts = int(user_data[1] or 0)
        correct_attempts = int(user_data[2] or 0)
        last_play_date = user_data[3]
        daily_plays = int(user_data[4] or 0)
        accuracy = (correct_attempts * 100 / attempts) if attempts > 0 else 0
        rank = await asyncio.to_thread(self.db.get_user_rank, score, platform_name)
        
        daily_limit = int(self.config.get("daily_play_limit", Config.DEFAULT_DAILY_LIMIT))
        today = time.strftime("%Y-%m-%d")
        
        if daily_limit < 0:
            remaining_plays = "无限次数"
        elif last_play_date == today:
            remaining = daily_limit - daily_plays
            remaining_plays = f"{remaining}次" if remaining > 0 else "0次"
        else:
            remaining_plays = f"{daily_limit}次"
        
        stats_text = (
            f"{identity_text}\n"
            f"✨ {user_name} 的歌词猜曲数据 ✨\n"
            f"🏆 总分: {score} 分\n"
            f"🎯 正确率: {accuracy:.1f}%\n"
            f"🎮 游戏次数: {attempts} 次\n"
            f"✅ 答对次数: {correct_attempts} 次\n"
            f"🏅 当前排名: 第 {rank} 名\n"
            f"📅 今日剩余: {remaining_plays}\n"
        )
        
        yield event.plain_result(stats_text)
    
    @_command("歌词猜曲排行榜", alias={"歌词猜曲排行", "pjsk歌词猜曲排行榜", "/歌词猜曲排行榜", "/歌词猜曲排行", "/pjsk歌词猜曲排行榜"})
    async def show_ranking(self, event: AstrMessageEvent):
        """显示排行榜"""
        if not self._is_group_allowed(event):
            reject_msg = self._get_whitelist_reject_message()
            if reject_msg:
                yield event.plain_result(reject_msg)
            return
        
        await asyncio.to_thread(self._cleanup_output_dir)
        
        ranking_count = self.config.get("ranking_display_count", 10)
        # 边界值验证：确保排行榜人数在合理范围内
        ranking_count = max(1, min(int(ranking_count), 50))
        rows = await asyncio.to_thread(self.db.get_ranking, ranking_count)
        
        if not rows:
            yield event.plain_result("还没有人参与过歌词猜曲游戏呢~ 快来成为第一个玩家吧！✨")
            return
        
        try:
            img_path = await asyncio.to_thread(
                self.image_generator.create_ranking_image, rows, self.output_dir
            )
            if img_path:
                yield event.image_result(str(img_path))
            else:
                yield event.plain_result("生成排行榜图片时出错。")
        except (IOError, OSError, ValueError, KeyError, TypeError) as e:
            logger.error(f"Failed to render ranking: {e}")
            yield event.plain_result("生成排行榜图片时出错。")
    
    @_command("歌词猜曲自定义名称", alias={"歌词猜曲昵称", "歌词猜曲名称", "歌词猜曲起名", "/歌词猜曲自定义名称", "/歌词猜曲昵称", "/歌词猜曲名称", "/歌词猜曲起名"})
    async def set_custom_name(self, event: AstrMessageEvent):
        """设置自定义名称"""
        if not self._is_group_allowed(event):
            reject_msg = self._get_whitelist_reject_message()
            if reject_msg:
                yield event.plain_result(reject_msg)
            return
        
        sender_id, platform_name = await self._get_account_identity_async(event)
        if self._is_event_user_blacklisted(event, sender_id):
            yield event.plain_result("抱歉，你已被禁止使用此功能 😔")
            return
        parts = event.message_str.strip().split(maxsplit=1)
        custom_name = parts[1].strip() if len(parts) > 1 else None
        
        if custom_name:
            if len(custom_name) > Config.MAX_CUSTOM_NAME_LENGTH:
                yield event.plain_result(f"自定义名称过长，最多{Config.MAX_CUSTOM_NAME_LENGTH}个字符哦~")
                return
            if not custom_name.replace(' ', '').isprintable():
                yield event.plain_result("自定义名称包含非法字符！")
                return
            await asyncio.to_thread(
                self.db.set_custom_name, sender_id, event.get_sender_name(), custom_name, platform_name
            )
            yield event.plain_result(f"好的！你的自定义名称已设置为：{custom_name} ✨")
        else:
            cleared = await asyncio.to_thread(
                self.db.set_custom_name, sender_id, event.get_sender_name(), None, platform_name
            )
            if cleared:
                yield event.plain_result("好的！你的自定义名称已清除 ✨")
            else:
                yield event.plain_result("你还没有参与过游戏哦~ 🎮")
    
    async def terminate(self):
        """插件终止时取消任务、停止在途自动模式并关闭外部资源。"""
        logger.info("Closing PJSK Guess Lyrics Plugin...")
        self._stopping = True

        for ev in list(self.auto_stop_events.values()):
            ev.set()
        self.auto_sessions.clear()
        self.auto_stop_events.clear()
        self.active_game_sessions.clear()
        self.game_sessions.clear()

        tasks = [task for task in self._background_tasks if task is not asyncio.current_task()]
        for task in tasks:
            task.cancel()
        if tasks:
            await asyncio.gather(*tasks, return_exceptions=True)
        self._background_tasks.clear()
        self.session_locks.clear()
        self.image_generator.clear_fonts()

        try:
            await self.cloud_jacket_loader.close()
        except Exception as e:
            logger.warning(f"关闭曲绘下载会话时出错: {e}")

        try:
            await self.master_data.terminate()
        except Exception as e:
            logger.warning(f"停止题库同步服务时出错: {e}")
