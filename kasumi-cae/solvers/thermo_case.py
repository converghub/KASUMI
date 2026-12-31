"""Rational CSV input and case selection for one compressive shock.

Public row numbers start at 1. Indices in certificates start at 0. No GUI,
CLI, or file values are interpreted as Python, Lean or floating point.
"""

import csv
import io
import json
import re
from dataclasses import astuple, dataclass
from fractions import Fraction as Q
from math import lcm

from .thermo_bounds import Bound, Reading, compute_floor, validate_floor, validate_rows
from .thermo_capped import (
    Capped,
    Incompatible,
    Obstruction,
    compute_capped,
    validate_capped,
    validate_obstruction,
)
from .thermo_surd import Surd

HEADINGS = ("volume", "entropy", "energy", "pressure", "temperature")
COLUMNS = ("比体積", "エントロピー", "内部エネルギー", "圧力", "温度")
CASE_BYTES = 98304
MAX_ROWS = 256
_GRID = 12
_NUMBER = re.compile(
    r"[+-]?(?:[0-9]+/[0-9]+|(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]{1,2})?)"
)


def strict_json(data):
    def distinct(pairs):
        result = dict(pairs)
        if len(pairs) != len(result):
            raise ValueError("JSON に同名の項目が重複しています。")
        return result

    def invalid(_):
        raise ValueError("小数と分数は文字列で入力してください。")

    try:
        return json.loads(
            data.decode("utf-8-sig"),
            parse_constant=invalid,
            parse_float=invalid,
            object_pairs_hook=distinct,
        )
    except (UnicodeError, json.JSONDecodeError, RecursionError) as e:
        raise ValueError("UTF-8 の JSON 形式を確認してください。") from e


def _q(s, name):
    if type(s) is not str or len(s) > 56 or not _NUMBER.fullmatch(s.strip()):
        raise ValueError(f"{name}は整数・小数・分数で入力してください。例 1.25, 5/4")
    try:
        x = Q(s.strip())
    except (ValueError, ZeroDivisionError) as e:
        raise ValueError(f"{name}の分数表記と分母を確認してください。") from e
    if max(abs(x.numerator), x.denominator) >= 10**24:
        raise ValueError(f"{name}は分子・分母を各24桁以内にしてください。")
    return x


def read_table(raw):
    if type(raw) is not str or len(raw) > CASE_BYTES:
        raise ValueError("96 KiB 以下の CSV を指定してください。")
    try:
        if len(raw.encode("utf-8")) > CASE_BYTES:
            raise ValueError("96 KiB 以下の CSV を指定してください。")
    except UnicodeError as exc:
        raise ValueError("UTF-8 の CSV を指定してください。") from exc
    reader = csv.reader(
        io.StringIO(raw.removeprefix("\ufeff"), newline=""), strict=True
    )
    data = []
    try:
        header = tuple(x.strip() for x in next(reader, []))
        if header not in (HEADINGS, COLUMNS):
            raise ValueError(f"CSV の1行目は {','.join(HEADINGS)} にしてください。")
        for i, fields in enumerate(reader, 1):
            if len(fields) != len(HEADINGS):
                raise ValueError(
                    f"物性表の {i} 点目は5列にしてください。空行も削除してください。"
                )
            if i > MAX_ROWS:
                raise ValueError(f"物性表は {MAX_ROWS} 点以下にしてください。")
            data.append(
                Reading(
                    *(_q(x, f"{i} 点目の{name}") for x, name in zip(fields, COLUMNS))
                )
            )
    except csv.Error as exc:
        raise ValueError(
            f"CSV の {reader.line_num} 行目の区切りか引用符を確認してください。"
        ) from exc
    if len(data) < 2:
        raise ValueError("衝撃波の前後を含めて2点以上の物性値が必要です。")
    return tuple(data)


def _row(n, count):
    if type(n) is not int or not 1 <= n <= count:
        raise ValueError(
            f"衝撃波の前後の点番号は1から{count}の整数で指定してください。"
        )
    return n - 1


@dataclass(frozen=True)
class Experiment:
    data: tuple[Reading, ...]
    left: int
    right: int
    t: Q | None
    floor: tuple[Q, Q]
    digits: int

    @property
    def a(self):
        return self.data[self.left]

    @property
    def b(self):
        return self.data[self.right]

    @property
    def query(self):
        return self.b.volume, self.a.entropy

    @property
    def measured(self):
        return next(
            (i for i, r in enumerate(self.data) if (r.volume, r.entropy) == self.query),
            None,
        )

    @property
    def mass_squared(self):
        return (self.b.pressure - self.a.pressure) / (self.a.volume - self.b.volume)

    def denominator(self):
        return lcm(
            *((x.denominator) for r in self.data for x in astuple(r)),
            *((x.denominator) for x in self.floor),
            self.t.denominator if self.t is not None else 1,
        )

    def csv(self):
        return (
            "\n".join(
                [",".join(HEADINGS)]
                + [",".join(map(str, astuple(r))) for r in self.data]
            )
            + "\n"
        )

    def options(self):
        return {
            "left": self.left + 1,
            "right": self.right + 1,
            "t": str(self.t) if self.t is not None else "",
            "pressure": str(self.floor[0]),
            "temperature": str(self.floor[1]),
            "digits": self.digits,
        }


def parse(request):
    if (
        type(request) is not dict
        or "table" not in request
        or request.keys()
        - {"table", "left", "right", "t", "pressure", "temperature", "digits"}
    ):
        raise ValueError("物性表と計算条件の項目名を確認してください。")
    data = read_table(request["table"])
    left = _row(request.get("left", 1), len(data))
    right = _row(request.get("right", 2), len(data))
    t = request.get("t", "")
    t = None if t == "" else _q(t, "曲率上限の逆数")
    floor = (
        _q(request.get("pressure", "0"), "圧力の下限"),
        _q(request.get("temperature", "0"), "温度の下限"),
    )
    digits = request.get("digits", _GRID)
    if type(digits) is not int or not 0 <= digits <= 24:
        raise ValueError("小数の桁数は0～24の整数で指定してください。")
    if min(floor) < 0:
        raise ValueError("圧力と温度の下限は非負で指定してください。")
    c = Experiment(data, left, right, t, floor, digits)
    if c.denominator().bit_length() > 256:
        raise ValueError(
            "共通分母が256ビットを超えました。物性値の分母を揃えてください。"
        )
    a, b = c.a, c.b
    if not (a.volume > b.volume and a.entropy < b.entropy and a.pressure < b.pressure):
        raise ValueError(
            "衝撃波の前後で比体積は減少、エントロピーと圧力は増加するように点番号を選んでください。"
        )
    jump = (a.pressure + b.pressure) * (a.volume - b.volume) / 2
    if b.energy != a.energy + jump:
        raise ValueError(
            f"衝撃波のエネルギー保存式と一致しません。他の値を固定すると後方の内部エネルギーは {a.energy + jump} です。"
        )
    validate_rows(data, *c.query, allow_known=True, curvature_time=t)
    return c


@dataclass(frozen=True)
class Measured:
    index: int


Proof = Measured | Bound | Capped | Obstruction


def solve(c: Experiment) -> Proof:
    if c.measured is not None:
        return Measured(c.measured)
    if c.t is None:
        return compute_floor(c.data, *c.query, floor=c.floor)
    try:
        return compute_capped(c.data, *c.query, c.t, floor=c.floor)
    except Incompatible as exc:
        return exc.obstruction


def check(c: Experiment, proof: Proof) -> tuple[Surd, Surd] | None:
    """Validate without searching. None means a proved contradiction."""
    if c.measured is not None:
        if (
            type(proof) is not Measured
            or type(proof.index) is not int
            or proof.index != c.measured
        ):
            raise ValueError("既知の状態を示す測定点番号と証明書が一致しません。")
        row = c.data[proof.index]
        if row.pressure <= c.floor[0] or row.temperature <= c.floor[1]:
            return None
        return Surd(row.energy), Surd(row.energy)
    if c.t is None:
        validate_floor(c.data, *c.query, proof, floor=c.floor)
        return (
            (Surd(proof.lower), Surd(proof.upper))
            if proof.lower < proof.upper
            else None
        )
    if type(proof) is Obstruction:
        validate_obstruction(c.data, *c.query, c.t, proof, floor=c.floor)
        return None
    validate_capped(c.data, *c.query, c.t, proof, floor=c.floor)
    return proof.lower.energy, proof.upper.energy
