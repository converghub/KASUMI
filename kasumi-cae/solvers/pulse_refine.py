"""Numerical mesh study of the standard feedback.Model pulses.

Only feedback_verified.json encloses the exact eight-cell system. Roots here
belong to cubic Hermite interpolants of sampled biases on [1,2]. Mesh and
time-step comparisons do not bound errors in a continuum limit.
"""

import ctypes
import json
import sys
from fractions import Fraction
from functools import cache
from pathlib import Path

import numpy as np
from scipy.interpolate import CubicHermiteSpline

from .driven import encode
from .feedback import HEATS

ROOT = Path(__file__).resolve().parents[1]
REFERENCE = ROOT.parent / "research/records/free_result/feedback_verified.json"
CELLS = (8, 16, 32, 64, 128, 256)
AMPLITUDES = ("3/5", "-3/10")
FIELDS = (
    "bias",
    "biasRate",
    "internal",
    "mechanical",
    "outerWork",
    "compression",
    *HEATS,
)


@cache
def _kernel():
    op = ctypes.CDLL(str(ROOT / "build/pulse-refine.dylib")).pulse_refine
    op.restype = ctypes.c_int
    op.argtypes = [
        ctypes.c_int,
        ctypes.c_int,
        ctypes.c_double,
        np.ctypeslib.ndpointer(
            dtype=np.float64, ndim=2, flags=("C_CONTIGUOUS", "WRITEABLE")
        ),
        ctypes.c_int,
    ]
    return op


def _crossing(t, bias, rate):
    # Use b' = -sum((K-K0)D/V²). Search *every* post-pulse interval,
    # including those with like-signed endpoint samples.
    post = slice(len(t) // 2, None)
    spline = CubicHermiteSpline(t[post], bias[post], rate[post])
    roots = spline.roots(extrapolate=False)
    if len(roots) != 1 or not 1 < roots[0] < 2:
        raise ArithmeticError(f"補間曲線の零点が想定と異なります {roots}")
    zero = float(roots[0])
    slope = float(spline(zero, 1))
    if not bias[len(t) // 2] * slope < 0 < bias[-1] * slope:
        raise ArithmeticError("補間曲線の零点の向きと両端の符号が矛盾します")
    return {"zero": zero, "direction": 1 if slope > 0 else -1, "rate": slope}


def _run(cells, amplitude, steps):
    if type(cells) is not int or cells not in CELLS or amplitude not in AMPLITUDES:
        raise ValueError("対象外のセル数または外圧です")
    if type(steps) is not int or steps < 32 or steps % 32:
        raise ValueError("時間分割数には32の正の倍数を指定してください")
    # Column 0 carries the running volume minimum. Slip is analytic.
    data = np.empty((steps + 1, len(FIELDS)), dtype=np.float64)
    rc = _kernel()(cells, steps, float(Fraction(amplitude)), data, data.shape[1])
    if rc or not np.isfinite(data).all() or data[-1, 0] <= 0:
        raise ArithmeticError(f"正体積・有限性を確認できません（ステップ {rc}）")
    t = np.linspace(0, 2, steps + 1)
    z = dict(zip(FIELDS[:-1], data.T[1:], strict=True))
    axial = 3 * t**2 / 32
    z["mechanical"] += axial
    z["slip"] = 3 * t / 16
    for name in HEATS:
        if z[name][0] != 0 or (np.diff(z[name]) < 0).any():
            raise ArithmeticError(f"累積発熱 {name} が初期値または単調性を満たしません")

    # The gas retains bulk heat. The other four channels leave the system.
    losses = sum(z[name] for name in HEATS[1:])
    work = z["outerWork"] + axial + z["slip"]
    gas, mech = z["internal"] - 0.5, z["mechanical"]
    residuals = {
        "total": gas + mech + losses - work,
        "internal": gas - z["compression"] - z["bulk"],
        "mechanical": mech + z["compression"] + z["bulk"] + losses - work,
    }
    worst = {k: float(np.max(np.abs(v))) for k, v in residuals.items()}
    if not all(x < 1e-11 for x in worst.values()):
        raise ArithmeticError(f"エネルギー収支が許容範囲外です {worst}")
    return z, {
        **_crossing(t, z["bias"], z["biasRate"]),
        "minVolume": float(data[-1, 0]),
        "maxAbsResidual": worst,
    }


def _check_eight(samples, result, case, ticks):
    """Compare binary64 values as rationals against both integer endpoints."""
    [event] = case["postPulseZeros"]
    lo, hi = event["time"]
    low_rate, high_rate = event["rate"]
    if (
        result["direction"] != event["direction"]
        or not low_rate <= Fraction(result["rate"]) * ticks <= high_rate
        or not lo <= Fraction(result["zero"]) * ticks <= hi
    ):
        raise ArithmeticError("8セルの零点が厳密包囲と一致しません")
    errors = {}
    for name in FIELDS:
        values = samples[name][:: (len(samples[name]) - 1) // 32]
        errors[name] = float(
            max(
                abs(Fraction(float(x)) - Fraction(bound, ticks))
                for x, row in zip(values, case["rows"], strict=True)
                for bound in row["interval"][name]
            )
        )
    if max(errors.values()) >= 1e-12:
        raise ArithmeticError(f"8セルの33時点で厳密包囲からの差が大きすぎます {errors}")
    return {"zeroTicks": [lo, hi], "maxAbsSampleDifference": errors}


def _row(cells, case, ticks):
    # Viscous rates grow like N². Resolve the pulse junction exactly on both grids.
    steps = max(32768, cells**2)
    coarse, first = _run(cells, case["amplitude"], steps // 2)
    fine, last = _run(cells, case["amplitude"], steps)
    delta = max(float(np.max(np.abs(fine[k][::2] - coarse[k]))) for k in FIELDS)
    shift = abs(first["zero"] - last["zero"])
    rate_shift = abs(first["rate"] - last["rate"])
    if (
        first["direction"] != last["direction"]
        or max(shift, rate_shift, delta) >= 1e-11
    ):
        raise ArithmeticError(
            f"{cells}セルの時間刻み半減で一致しません {shift}, {rate_shift}, {delta}"
        )
    row = {
        "cells": cells,
        "steps": steps,
        **last,
        "bias1": float(fine["bias"][steps // 2]),
        "bias2": float(fine["bias"][-1]),
        "heat": {k: float(fine[k][-1]) for k in HEATS},
        "stepHalving": {
            "absZeroShift": shift,
            "absRateShift": rate_shift,
            "maxAbsCommonSampleDifference": delta,
            "absHeatDifference": {
                k: float(abs(fine[k][-1] - coarse[k][-1])) for k in HEATS
            },
            "coarseMinVolume": first["minVolume"],
            "coarseMaxAbsResidual": first["maxAbsResidual"],
        },
    }
    if cells == 8:
        row["reference"] = _check_eight(fine, last, case, ticks)
    return row


def record():
    report = json.loads(REFERENCE.read_bytes())
    if (
        tuple(c["amplitude"] for c in report["cases"]) != AMPLITUDES
        or report["ticks"] != 10**20
    ):
        raise ValueError("8セルの参照条件が異なります")
    cases = []
    for case in report["cases"]:
        rows = [_row(n, case, report["ticks"]) for n in CELLS]
        cases.append({"amplitude": case["amplitude"], "rows": rows})
    return {
        "method": "binary64 RK4, cubic Hermite zeros of bias",
        "scope": "finite-cell numerical experiment",
        "window": [1, 2],
        "heatTime": 2,
        "referenceTicks": report["ticks"],
        "cases": cases,
    }


if __name__ == "__main__":
    sys.stdout.write(encode(record()))
