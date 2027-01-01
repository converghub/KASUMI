"""3次元セルの誤差積分を有理数で評価します。既定では等体積の二状態を使います。

--stdin では JSON 配列を読みます。各要素は次のキーを持つオブジェクトです。
  m, rho, k, p    セルの参照体積、密度、剛性、圧力係数
  F, j, v         基準変形勾配、正の有理数 j (j³ = det F)、基準速度
  W, A, J         速度、変形勾配、行列式の各積分値。平均値ではありません。
  upper           全エネルギー積分の上界
v, W は長さ3、F, A は3行3列の配列です。数値は整数・小数・分数の文字列です。
既約分数の分子・分母は入力ごとに各64桁以内です。m, rho, J は正、k, p は非負です。
J は独立した測定量です。一般に m det(A/m) とは一致しません。

出力の cells は各入力の標準形 input、エネルギー積分の下限 lower、誤差積分の上限
error_bound を返し、totals に upper, lower, error_bound の和を返します。
既定例だけ demo に二状態 samples と実誤差 actual_error を付けます。
実際の場での可積分性、正の行列式、入力した積分値と上界の正しさは仮定です。
"""

import argparse
import json
import sys
from decimal import Decimal
from fractions import Fraction as Q

from .cubic_flux import rational

_SCALARS = ("m", "rho", "k", "p", "j", "J", "upper")
_KEYS = {*_SCALARS, "v", "W", "F", "A"}


def _object(pairs):
    obj = dict(pairs)
    if len(pairs) != len(obj):
        raise ValueError("JSON のキーが重複しています。")
    return obj


def _strings(value):
    if type(value) is list:
        return [_strings(x) for x in value]
    if type(value) is dict:
        return {k: _strings(x) for k, x in value.items()}
    # Sums over many cells can exceed Python's integer-to-string digit limit.
    # Conversion of an integer to Decimal is exact, including for long denominators.
    if value.denominator == 1:
        return str(Decimal(value.numerator))
    return f"{Decimal(value.numerator)}/{Decimal(value.denominator)}"


def _triple(xs, parse):
    if type(xs) is not list or len(xs) != 3:
        raise ValueError("各ベクトルと行列の各方向に3成分が必要です。")
    return [parse(x) for x in xs]


def _vector(xs):
    return _triple(xs, rational)


def _det(matrix):
    (a, b, c), (d, e, f), (g, h, i) = matrix
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def _read(row):
    if type(row) is not dict or set(row) != _KEYS:
        raise ValueError("入力データの項目を確認してください。")
    c = {key: rational(row[key]) for key in _SCALARS}
    for key in ("v", "W"):
        c[key] = _vector(row[key])
    for key in ("F", "A"):
        c[key] = _triple(row[key], _vector)
    if c["m"] <= 0 or c["rho"] <= 0 or c["k"] < 0 or c["p"] < 0:
        raise ValueError("m, rho は正、k, p は非負である必要があります。")
    if c["j"] <= 0 or c["J"] <= 0 or _det(c["F"]) != c["j"] ** 3:
        raise ValueError("正の j, J と j³ = det F が必要です。")
    return c


def _dot(x, y):
    return sum((a * b for a, b in zip(x, y, strict=True)), Q(0))


def _flat(matrix):
    return [x for row in matrix for x in row]


def _delta(moment, m, reference):
    return [x - m * y for x, y in zip(moment, reference, strict=True)]


def _energy(c, gradient, root, velocity):
    f = _flat(gradient)
    invariant = _dot(f, f)
    return (
        c["rho"] / 2 * _dot(velocity, velocity)
        + c["k"] * invariant * (invariant - 3 * root**2) / 3
        + c["p"] / root**3
    )


def _moments(c):
    """cellObservation in material_cell.lean and a consistency check."""
    m, rho, k, p, j = (c[key] for key in ("m", "rho", "k", "p", "j"))
    f, v = _flat(c["F"]), c["v"]
    invariant = _dot(f, f)
    weight = 2 * invariant / 3 - j**2
    dw = _delta(c["W"], m, v)
    da = _delta(_flat(c["A"]), m, f)
    dj = c["J"] - m * j**3
    lower = (
        m * _energy(c, c["F"], j, v)
        + rho * _dot(v, dw)
        + k * (2 * weight * _dot(f, da) - 2 * invariant / (3 * j) * dj)
        - p / j**6 * dj
    )
    # Cauchy-Schwarz applied separately to the three nonnegative error terms.
    # For one constant state these inequalities are equalities.
    floor = (
        rho / (2 * m) * _dot(dw, dw)
        + k * weight / m * _dot(da, da)
        + p * dj**2 / (c["J"] * j**6)
    )
    return lower, floor


def evaluate(cells):
    """Apply cell_bound_from_moments cellwise, then sum the integrals."""
    if type(cells) is not list:
        raise ValueError("セルは JSON 配列で指定してください。")
    reports = []
    upper_sum, lower_sum = Q(0), Q(0)
    for index, raw in enumerate(cells):
        try:
            c = _read(raw)
            lower, floor = _moments(c)
            upper = c["upper"]
            # The kinetic and reciprocal-volume energies also bound the total
            # from below, independently of a possibly negative observation.
            minimum = (
                c["rho"] / (2 * c["m"]) * _dot(c["W"], c["W"])
                + c["p"] * c["m"] ** 2 / c["J"]
            )
            if upper < max(minimum, lower + floor):
                raise ValueError("全エネルギー上界が観測積分と矛盾します。")
        except ValueError as exc:
            raise ValueError(f"cells[{index}] の入力を確認してください。{exc}") from exc
        reports.append({"input": c, "lower": lower, "error_bound": upper - lower})
        upper_sum += upper
        lower_sum += lower
    totals = {
        "upper": upper_sum,
        "lower": lower_sum,
        "error_bound": upper_sum - lower_sum,
    }
    return _strings({"cells": reports, "totals": totals})


def demo():
    """Integrate two equally weighted states before discarding their local data."""
    c = {
        "m": Q(1),
        "rho": Q(2),
        "k": Q(2, 3),
        "p": Q(1),
        "F": [[8, 0, 0], [0, 1, 0], [0, 0, 1]],
        "j": Q(2),
        "v": [0, 0, 0],
    }
    samples = []
    upper, actual = Q(0), Q(0)
    for sign in (1, -1):
        g = [row.copy() for row in c["F"]]
        g[1][2] = sign * Q(1, 8)
        w = [0, sign * Q(1, 4), 0]
        weight = Q(1, 2)
        samples.append({"weight": weight, "G": g, "w": w, "r": c["j"]})
        upper += weight * _energy(c, g, c["j"], w)
        _, error = _moments({**c, "W": w, "A": g, "J": _det(g)})
        actual += weight * error

    axes = range(3)
    c["W"] = [sum(s["weight"] * s["w"][i] for s in samples) for i in axes]
    c["A"] = [
        [sum(s["weight"] * s["G"][i][l] for s in samples) for l in axes] for i in axes
    ]
    c["J"] = sum(s["weight"] * _det(s["G"]) for s in samples)
    c["upper"] = upper
    report = evaluate([_strings(c)])
    report["demo"] = _strings({"samples": samples, "actual_error": actual})
    return report


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument(
        "--stdin", action="store_true", help="標準入力のセル配列を評価する"
    )
    args = parser.parse_args()
    try:
        result = (
            evaluate(json.load(sys.stdin, object_pairs_hook=_object))
            if args.stdin
            else demo()
        )
    except (ValueError, RecursionError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, allow_nan=False, indent=2))


if __name__ == "__main__":
    main()
