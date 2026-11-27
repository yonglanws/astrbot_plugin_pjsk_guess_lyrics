"""PJSK 歌词猜曲插件的绑定适配器。

中央 QQ 官方机器人绑定插件通过 duck typing 发现本适配器（``binding_adapter``
属性），用于把中央绑定结果扇出到本插件，或在旧命令中委托中央处理。

约束：
- 不 import 本插件 ``main``（``main`` 会 import 本模块，避免循环）。
- 不 import 其他插件，也不 import 中央插件。
- 只用标准库；``astrbot.api.logger`` 不可用时回退到 ``logging``。
"""

from __future__ import annotations

import asyncio
import inspect
import os
import sqlite3
from pathlib import Path
from typing import Any, ClassVar

try:
    from astrbot.api import logger
except ImportError:  # pragma: no cover - 单测/独立导入
    import logging

    logger = logging.getLogger("astrbot_plugin_pjsk_guess_lyrics")

BINDING_ADAPTER_VERSION = 1


LOCAL_PLATFORM = "qq_official"
LEGACY_PLATFORM_TYPE = "qq_official"
BINDING_TABLE = "account_bindings"
EXPECTED_TABLES = ("user_stats", BINDING_TABLE)
EXPECTED_BINDING_COLUMNS = frozenset(
    {"official_platform", "official_user_id", "qq_user_id", "bound_at"}
)
MAX_BINDINGS_PER_QQ = 2


def _result(
    status: str,
    message: str = "",
    *,
    rows_affected: int = 0,
    requires_reload: bool = False,
    details: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """构造统一适配器结果。"""

    return {
        "status": status,
        "message": str(message or "")[:500],
        "rows_affected": max(0, int(rows_affected or 0)),
        "requires_reload": bool(requires_reload),
        "details": dict(details or {}),
    }


class BindingAdapter:
    """歌词猜曲插件绑定适配器（同步 sqlite3 + asyncio.to_thread）。"""

    plugin_name = "astrbot_plugin_pjsk_guess_lyrics"
    display_name = "PJSK歌词猜曲插件"
    version = BINDING_ADAPTER_VERSION
    capabilities: ClassVar[set[str]] = {
        "bind",
        "unbind",
        "export",
        "has_binding",
        "preflight",
        "health",
    }

    def __init__(self, plugin: Any):
        # 构造期不做任何 I/O；DB 由插件自身初始化。
        self.plugin = plugin

    # ---------- 本地 DB 辅助 ----------

    @property
    def _db(self) -> Any:
        return getattr(self.plugin, "db", None)

    def _db_path(self) -> str:
        for holder in (self.plugin, self._db):
            path = getattr(holder, "db_path", None) if holder is not None else None
            if path:
                return str(path)
        return ""

    @staticmethod
    async def _call(fn: Any, *args: Any, **kwargs: Any) -> Any:
        """同步方法放到线程池，异步方法直接 await。"""

        if inspect.iscoroutinefunction(fn):
            return await fn(*args, **kwargs)
        value = await asyncio.to_thread(fn, *args, **kwargs)
        if inspect.isawaitable(value):
            value = await value
        return value

    @staticmethod
    def _supports_force(fn: Any) -> bool:
        try:
            return "force" in inspect.signature(fn).parameters
        except (TypeError, ValueError):
            return False

    @staticmethod
    def _local_platform(platform_type: str) -> str:
        """本地 schema 只认 ``qq_official``。"""

        return LOCAL_PLATFORM

    async def _resolve(self, openid: str) -> str:
        db = self._db
        if db is None:
            raise RuntimeError("本地数据库服务不可用")
        resolved = await self._call(db.resolve_user_id, LOCAL_PLATFORM, str(openid))
        return str(resolved)

    async def _count(self, qq: str) -> int:
        db = self._db
        if db is None:
            raise RuntimeError("本地数据库服务不可用")
        count = await self._call(db.count_qq_bindings, str(qq))
        return int(count or 0)

    # ---------- 协议方法 ----------

    async def has_binding(self, platform_type: str, openid: str) -> bool:
        """官方账号是否已在本插件绑定。任何异常都按未绑定处理。"""

        try:
            self._local_platform(platform_type)
            source = str(openid)
            return (await self._resolve(source)) != source
        except Exception:  # noqa: BLE001
            return False

    async def preflight(self, platform_id: str, openid: str, qq: str) -> dict[str, Any]:
        """绑定前只读预检：本地是否已绑定、目标 QQ 名额、DB 是否可用。"""

        try:
            source = str(openid)
            target = str(qq)
            db_info = await asyncio.to_thread(self._inspect_db, False)
            if not db_info["ready"]:
                return _result(
                    "failed",
                    db_info["message"] or "本地数据库不可读或尚未初始化。",
                    details={
                        "db_ready": False,
                        "bound_qq": None,
                        "target_count": 0,
                        "would_hit_local_limit": False,
                        "has_binding": False,
                        "platform_id": str(platform_id),
                    },
                )
            resolved = await self._resolve(source)
            bound = resolved != source
            target_count = await self._count(target)
            details = {
                "db_ready": True,
                "bound_qq": resolved if bound else None,
                "target_count": target_count,
                "would_hit_local_limit": target_count >= MAX_BINDINGS_PER_QQ,
                "has_binding": bound,
                "platform_id": str(platform_id),
            }
            if bound and resolved != target:
                return _result(
                    "conflict",
                    f"当前官方机器人账号已经绑定至 QQ号 {resolved}。",
                    details=details,
                )
            return _result("ok", "", details=details)
        except Exception as exc:  # noqa: BLE001
            logger.warning("歌词猜曲绑定预检失败: %s", type(exc).__name__)
            return _result(
                "failed",
                f"绑定预检失败：{type(exc).__name__}",
                details={"db_ready": False},
            )

    async def bind(
        self,
        platform_id: str,
        openid: str,
        qq: str,
        *,
        force: bool = True,
    ) -> dict[str, Any]:
        """调用本地合并逻辑绑定；幂等、无异常外泄。"""

        try:
            db = self._db
            if db is None:
                return _result("unsupported", "本地数据库服务不可用。")
            source = str(openid)
            target = str(qq)
            resolved = await self._resolve(source)
            if resolved == target:
                return _result(
                    "skipped",
                    f"该官方机器人账号已经绑定至 QQ号 {target}，无需重复绑定。",
                    details={"bound_qq": target, "platform_id": str(platform_id)},
                )
            if resolved != source:
                return _result(
                    "conflict",
                    f"当前官方机器人账号已经绑定至 QQ号 {resolved}。",
                    details={"bound_qq": resolved, "platform_id": str(platform_id)},
                )

            bind_fn = db.bind_official_account
            supports_force = self._supports_force(bind_fn)
            kwargs = {"force": bool(force)} if supports_force else {}
            bound = await self._call(bind_fn, source, target, **kwargs)
            if bound:
                return _result(
                    "ok",
                    f"绑定成功！官方机的历史分数已迁移至 QQ号 {target}。",
                    rows_affected=1,
                    details={
                        "bound_qq": target,
                        "force": bool(force),
                        "force_supported": supports_force,
                        "platform_id": str(platform_id),
                    },
                )

            # 本地返回 False：重新读状态区分 skipped / conflict / failed。
            resolved_after = await self._resolve(source)
            if resolved_after == target:
                return _result(
                    "skipped",
                    f"该官方机器人账号已经绑定至 QQ号 {target}，无需重复绑定。",
                    details={"bound_qq": target, "platform_id": str(platform_id)},
                )
            if resolved_after != source:
                return _result(
                    "conflict",
                    f"当前官方机器人账号已经绑定至 QQ号 {resolved_after}。",
                    details={
                        "bound_qq": resolved_after,
                        "platform_id": str(platform_id),
                    },
                )
            count = await self._count(target)
            if count >= MAX_BINDINGS_PER_QQ and not (force and supports_force):
                return _result(
                    "conflict",
                    "绑定失败：该QQ号已绑定两个官机账号，无法继续绑定。",
                    details={
                        "target_count": count,
                        "would_hit_local_limit": True,
                        "platform_id": str(platform_id),
                    },
                )
            return _result(
                "failed",
                "绑定失败：该官方账号可能已绑定，请稍后重试。",
                details={"target_count": count, "platform_id": str(platform_id)},
            )
        except Exception as exc:  # noqa: BLE001
            logger.error("歌词猜曲绑定适配器失败: %s", type(exc).__name__)
            return _result("failed", f"绑定失败：{type(exc).__name__}")

    async def unbind(self, platform_id: str, openid: str) -> dict[str, Any]:
        """调用本地解绑逻辑；未绑定返回 skipped。"""

        try:
            db = self._db
            if db is None:
                return _result("unsupported", "本地数据库服务不可用。")
            source = str(openid)
            resolved = await self._resolve(source)
            if resolved == source:
                return _result(
                    "skipped",
                    "当前官方机器人账号尚未绑定QQ号。",
                    details={"platform_id": str(platform_id)},
                )
            removed = await self._call(db.unbind_official_account, source)
            if removed:
                return _result(
                    "ok",
                    f"解绑成功，该官方机器人账号已解除与 QQ号 {resolved} 的绑定。",
                    rows_affected=1,
                    details={"unbound_qq": resolved, "platform_id": str(platform_id)},
                )
            return _result(
                "failed",
                "解绑失败，请稍后重试。",
                details={"platform_id": str(platform_id)},
            )
        except Exception as exc:  # noqa: BLE001
            logger.error("歌词猜曲解绑适配器失败: %s", type(exc).__name__)
            return _result("failed", f"解绑失败：{type(exc).__name__}")

    async def export_bindings(self) -> list[dict[str, Any]]:
        """只读导出本地绑定行，字段对齐中央 LegacyBinding。"""

        try:
            return await asyncio.to_thread(self._export_bindings_sync)
        except Exception as exc:  # noqa: BLE001
            logger.warning("歌词猜曲导出绑定失败: %s", type(exc).__name__)
            return []

    async def health(self) -> dict[str, Any]:
        """只读健康检查；绝不抛异常。"""

        try:
            info = await asyncio.to_thread(self._inspect_db, True)
            status = "ok" if info["ready"] else "failed"
            message = "" if info["ready"] else (info["message"] or "本地数据库不可用。")
            result = _result(
                status,
                message,
                rows_affected=info.get("binding_rows", 0),
                details=info,
            )
            # 兼容 notes §4.7 的 health 顶层字段。
            result.update(
                {
                    "plugin_name": self.plugin_name,
                    "db_path": info.get("db_path", ""),
                    "tables": info.get("tables", {}),
                    "binding_rows": info.get("binding_rows", 0),
                    "quick_check": info.get("quick_check", ""),
                    "ready": bool(info.get("ready")),
                }
            )
            return result
        except Exception as exc:  # noqa: BLE001
            logger.warning("歌词猜曲绑定健康检查失败: %s", type(exc).__name__)
            return _result(
                "failed",
                f"健康检查失败：{type(exc).__name__}",
                details={"db_ready": False, "ready": False},
            )

    # ---------- 只读 SQLite ----------

    @staticmethod
    def _ro_uri(path: str) -> str:
        return Path(path).resolve().as_uri() + "?mode=ro"

    def _inspect_db(self, include_quick_check: bool) -> dict[str, Any]:
        info: dict[str, Any] = {
            "db_path": self._db_path(),
            "db_exists": False,
            "db_ready": False,
            "ready": False,
            "tables": {},
            "binding_columns": [],
            "binding_rows": 0,
            "quick_check": "",
            "message": "",
        }
        path = info["db_path"]
        if not path or not os.path.isfile(path):
            info["message"] = "本地数据库文件不存在。"
            return info
        info["db_exists"] = True
        conn = sqlite3.connect(self._ro_uri(path), uri=True, timeout=5.0)
        try:
            conn.execute("PRAGMA busy_timeout=5000")
            names = {
                str(row[0])
                for row in conn.execute(
                    "SELECT name FROM sqlite_master WHERE type = 'table'"
                ).fetchall()
            }
            info["tables"] = {name: name in names for name in EXPECTED_TABLES}
            missing_tables = [
                name for name, present in info["tables"].items() if not present
            ]
            missing_columns: list[str] = []
            if BINDING_TABLE in names:
                columns = {
                    str(row[1])
                    for row in conn.execute(
                        f"PRAGMA table_info({BINDING_TABLE})"
                    ).fetchall()
                }
                info["binding_columns"] = sorted(columns)
                missing_columns = sorted(EXPECTED_BINDING_COLUMNS - columns)
                row = conn.execute(f"SELECT COUNT(*) FROM {BINDING_TABLE}").fetchone()
                info["binding_rows"] = int(row[0] or 0) if row else 0
            else:
                missing_columns = sorted(EXPECTED_BINDING_COLUMNS)
            if include_quick_check:
                row = conn.execute("PRAGMA quick_check").fetchone()
                info["quick_check"] = str(row[0] or "") if row else ""
        finally:
            conn.close()

        if missing_tables:
            info["message"] = "本地数据库缺少表：" + ", ".join(missing_tables)
        elif missing_columns:
            info["message"] = f"本地表 {BINDING_TABLE} 缺少列：" + ", ".join(
                missing_columns
            )
        elif include_quick_check and info["quick_check"].lower() != "ok":
            info["message"] = f"SQLite quick_check 未通过：{info['quick_check']}"
        else:
            info["db_ready"] = True
            info["ready"] = True
        return info

    def _export_bindings_sync(self) -> list[dict[str, Any]]:
        path = self._db_path()
        if not path or not os.path.isfile(path):
            return []
        conn = sqlite3.connect(self._ro_uri(path), uri=True, timeout=5.0)
        conn.row_factory = sqlite3.Row
        try:
            conn.execute("PRAGMA busy_timeout=5000")
            rows = conn.execute(
                f"SELECT official_platform, official_user_id, qq_user_id, bound_at "
                f"FROM {BINDING_TABLE} WHERE official_platform = ? "
                "ORDER BY bound_at, official_user_id",
                (LOCAL_PLATFORM,),
            ).fetchall()
        finally:
            conn.close()
        return [
            {
                "source_plugin": self.plugin_name,
                "platform_type": LEGACY_PLATFORM_TYPE,
                "openid": str(row["official_user_id"]),
                "qq": str(row["qq_user_id"]),
                "bound_at": row["bound_at"],
            }
            for row in rows
        ]
