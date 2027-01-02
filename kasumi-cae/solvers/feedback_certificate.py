"""Apply Feedback.reading_error to the fixed eight-cell experiment.

The target uses exact rational parameters. Stored observations are decoded
as binary64, then compared as exact rationals. No ODE solver or reference
trajectory is used. These are global outer bounds, not truncation estimates.
"""

import json
import sys
from fractions import Fraction as Q
from math import isfinite, isqrt, sqrt

from .driven import encode
from .feedback import HEATS

SCALE = 10**12


def _format(ticks):
    return f"{ticks // SCALE}.{ticks % SCALE:012d}"


def _up(x):
    return _format(-((-x * SCALE) // 1))


def _root_ticks(x):
    lo = isqrt((x * SCALE**2) // 1)
    return lo, lo + int(lo**2 < x * SCALE**2)


def _reading(x):
    if type(x) not in (float, int) or not isfinite(x):
        raise ValueError("有限の観測値が必要です")
    return Q(x)


def _case(case, a):
    if _reading(case["amplitude"]) != Q(float(a)) or len(case["rows"]) != 33:
        raise ValueError("規定の外圧と観測時刻を使用してください")
    k = 1 + a
    v = Q(1, 16)
    budget = a**2 / (2 * k)
    bulk = ((budget + 2 * v) / v) ** 2 * budget
    lower = _root_ticks(min(k, 1 / k))[0]
    upper = _root_ticks(max(k, 1 / k))[1]
    results = []
    for i, row in enumerate(case["rows"]):
        t = _reading(row["time"])
        if t != Q(i, 16) or len(row["Q"]) != 8 or set(row["heat"]) != set(HEATS):
            raise ValueError("時刻または観測量の不一致")
        wall = _reading(row["Q"][-1])
        if wall <= 0:
            raise ValueError("半径の二乗が正ではありません")
        radius = sqrt(wall)
        slip = Q(3, 16) * t
        bounds = [
            (Q(lower, SCALE), Q(upper, SCALE)),
            (0, bulk),
            *[(0, budget)] * 3,
            (slip, slip),
        ]
        errors = {}
        for name, (lo, hi) in zip(("radius", *HEATS), bounds, strict=True):
            reading = Q(radius) if name == "radius" else _reading(row["heat"][name])
            errors[name] = _up(max(reading - lo, hi - reading))
        results.append({"radius": radius, "errors": errors})
    return {
        "amplitude": str(a),
        "radius": [_format(lower), _format(upper)],
        "budget": str(budget),
        "bulkCap": str(bulk),
        "rows": results,
    }


def _matches(value, expected):
    if isinstance(expected, dict):
        return (
            isinstance(value, dict)
            and value.keys() == expected.keys()
            and all(_matches(value[k], v) for k, v in expected.items())
        )
    if isinstance(expected, list):
        return (
            isinstance(value, list)
            and len(value) == len(expected)
            and all(_matches(x, y) for x, y in zip(value, expected, strict=True))
        )
    return type(value) in (int, float) and value == expected


def certify(record):
    tube = {
        "reference": 1,
        "liquid_area": 1 / 8,
        "solid_area": 1 / 4,
        "liquid_density": 1,
        "solid_density": 3,
        "drag": 1 / 4,
        "liquid_viscosity": 1 / 32,
        "modulus": 2,
        "solid_viscosity": 1 / 16,
    }
    expected = {
        "cells": 8,
        "kappa": 0.015,
        "beta": 0.75,
        "s0": 0.5,
        "tube": tube,
        "masses": [1 / 16] * 7 + [0],
        "end": 2,
        "steps": 1024,
    }
    if any(not _matches(record.get(key), value) for key, value in expected.items()):
        raise ValueError("標準8セルのモデルと条件が一致しません")
    return [
        _case(c, a) for c, a in zip(record["cases"], (Q(3, 5), Q(-3, 10)), strict=True)
    ]


if __name__ == "__main__":
    sys.stdout.write(encode(certify(json.load(sys.stdin))))
