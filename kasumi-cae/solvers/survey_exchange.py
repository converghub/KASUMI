"""Exchange signed measurements without the flow case or its solution.

The header and all grid fields bind each row to its acquisition protocol.
Rationals are interpreted exactly. For thermal-only and hybrid protocols
the target is entirely separate from the observation schedule.
"""

import csv
import io
import re
from fractions import Fraction as Q

from .impact_core import Resolution
from .impact_interval import I, precision
from .impact_report import encode
from .survey_grid import Grid
from .survey_inverse import LABELS, LAYOUTS, Sample, decode, schedule

HEADER = ("channel", "duration", "layers", "steps", "sweeps", "value", "abs_error")
_NUMBER = re.compile(
    r"[+-]?(?:[0-9]+/[0-9]+|(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]{1,3})?)"
)
TABLE_LIMIT = 16384


def table(header, rows):
    out = io.StringIO(newline="")
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(header)
    writer.writerows(rows)
    return out.getvalue().encode("utf-8-sig")


def measurements(mode, T, devices):
    rows = []
    for name in LAYOUTS[mode]:
        item = devices[name]
        rows.append(
            [name, T, *(item["grid"] or ("", "", "")), item["value"], item["abs_error"]]
        )
    return table(HEADER, rows)


def recovery_csv(result, T, mode=None, grid=None):
    status = "inconsistent" if result["inconsistent"] else "conditional"
    excluded = status == "inconsistent"
    return table(
        (
            "component",
            "name",
            "estimate",
            "abs_error",
            "lower",
            "upper",
            "input_error",
            "rounding",
            "status",
            "compatibility",
            "mode",
            "duration",
            "layers",
            "steps",
            "sweeps",
        ),
        [
            [
                k,
                LABELS[k],
                v["value"],
                "" if excluded else v["radius"][1],
                *(("", "") if excluded else v["bounds"]),
                "" if excluded else v["noise"][1],
                "" if excluded else v["rounding"][1],
                status,
                result["compatibility"]["kind"],
                mode or result["mode"],
                T,
                *(grid or result["grid"]),
            ]
            for k, v in result["estimates"].items()
        ],
    )


def rational(s):
    if len(s) > 96 or not _NUMBER.fullmatch(s):
        raise ValueError("読みは整数・小数・分数で指定してください。")
    try:
        x = Q(s)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError("読みの数値と分母を確認してください。") from exc
    if abs(x) > 10**100 or x.denominator > 10**400:
        raise ValueError("有理数の大きさが読取範囲を超えています。")
    return x


def valid_target(d):
    if max(d.m, d.n) > 10**6 or not 1 <= d.j <= 32:
        raise ValueError(
            "層数・時間分割数は1〜1000000、反復回数は1〜32で指定してください。"
        )


def _grid(a, b, c):
    if not any((a, b, c)):
        return None
    if not all(re.fullmatch(r"[0-9]{1,7}", s) for s in (a, b, c)):
        raise ValueError("計算出力には分割数と反復回数をすべて指定してください。")
    return Grid(int(a), int(b), int(c))


def parse(raw, target=None):
    if not isinstance(raw, bytes) or len(raw) > TABLE_LIMIT:
        raise ValueError("16 KiB 以下の測定 CSV を指定してください。")
    try:
        reader = csv.reader(
            io.StringIO(raw.decode("utf-8-sig"), newline=""), strict=True
        )
        if tuple(next(reader, ())) != HEADER:
            raise ValueError("測定 CSV の列名と順序を確認してください。")
        rows = list(reader)
    except (UnicodeError, csv.Error) as exc:
        raise ValueError("UTF-8 の CSV を指定してください。") from exc
    if len(rows) not in (3, 5) or any(len(row) != len(HEADER) for row in rows):
        raise ValueError("3個または5個の読みを7列で指定してください。")
    data = {}
    times = set()
    grids = {}
    for row in rows:
        name, time, m, n, j, v, e = (s.strip() for s in row)
        if name in data:
            raise ValueError("測定チャンネルが重複しています。")
        data[name] = Sample(rational(v), rational(e))
        times.add(rational(time))
        grids[name] = _grid(m, n, j)
    if len(times) != 1 or not Q(1, 10**14) <= (T := times.pop()) <= 100:
        raise ValueError("全て同じ観測時間 T（1e-14〜100）の読みを指定してください。")
    mode = next((k for k, keys in LAYOUTS.items() if set(data) == set(keys)), None)
    if mode is None:
        raise ValueError("チャンネルの組合せを確認してください。")
    if target is None:
        if mode != "stops" or grids["target"] is None:
            raise ValueError("復元先の --layers --steps --sweeps が必要です。")
        target = grids["target"]
    valid_target(target)
    if grids != dict(zip(LAYOUTS[mode], schedule(T, target, mode), strict=True)):
        raise ValueError("観測方式と測定時の分割数・反復回数が一致しません。")
    return mode, T, target, data


def resolve(T, d, mode, data):
    """Select precision solely from the observations, grid and duration."""
    last = None
    for bits in (224, 384, 640, 896):
        with precision(bits):
            try:
                last = {"bits": bits, **decode(T, d, mode, data)}
                if last["compatibility"]["kind"] != "undetermined":
                    return last
            except (Resolution, ZeroDivisionError) as exc:
                why = str(exc)
    if last is not None:
        return last
    raise ValueError(why + " 照合精度が不足しています。")


def analyze(raw, target=None):
    return analyze_parsed(*parse(raw, target))


def analyze_parsed(mode, T, d, data):
    recovered = resolve(T, d, mode, data)
    out = {
        "format": "kasumi-survey-1",
        "status": "inconsistent" if recovered["inconsistent"] else "conditional",
        "mode": mode,
        "duration": I(T),
        "grid": d.array(),
        **recovered,
    }
    return encode(out, False), encode(out, True)
