"""Reproducible synthetic measurements, separate from their inversion.

The five thermal controls integrate transported internal energy with
reversible work removed. The two short protocols also use stopped
open-cell increments. Field samples and display resolution never enter.
"""

from fractions import Fraction as Q

from .impact_core import Resolution, confirm, positive, value
from .impact_interval import I, precision
from .impact_report import directed, printed
from .survey_cone import MOMENTS
from .survey_exchange import measurements, resolve
from .survey_grid import deviations, factors, increment, target
from .survey_inverse import DEFECTS, HEATS, LAYOUTS, THERMAL, Sample, schedule


def thermal(q):
    # In the translating frame the axial flux minus work gives the
    # shock term. The top flux includes all four shear contributions.
    # The last three use the analytic moment representation of the
    # shaped boundary flux (the matrix identity in ImpactSurveyScans).
    flat = q["storage"] + q["exterior"] - q["work"]
    shear = (q["drag"], q["viscous"], q["solid"])
    shaped = [
        flat + 3 * sum(w * s for w, s in zip(row, shear, strict=True))
        for row in MOMENTS
    ]
    return dict(zip(THERMAL, (flat, flat + 3 * q["top"], *shaped), strict=True))


def sample(reading, error):
    """The absolute allowance covers rounding to a float or its decimal text."""
    v = printed(reading, I(error))
    return {
        "value": v["value"],
        "abs_error": directed(v["radius"].hi, True),
        "rounding": v["allowance"],
        "ideal": reading,
    }


def saved(d):
    return Sample(Q(str(d["value"])), Q(str(d["abs_error"])))


def check_inverse(out, truth):
    if out["inconsistent"]:
        raise ArithmeticError("復元結果の必要条件を満たしません。")
    for k, rec in out["estimates"].items():
        confirm(rec["bounds"] - truth[k], "復元した" + k)
    confirm(out["increment"] - truth["increment"], "比較計算の増分")


def measure(params, state, q, bits):
    T = Q(str(params["duration"]))
    d = target(params)
    g = factors(T, d)
    nu, k, alpha, W, rho, L, R = (
        value(params[key])
        for key in ("nu", "stiffness", "alpha", "drift", "density", "length", "radius")
    )
    mass = 2 * L * R * rho * (1 + state["ratio"])
    U = mass * W**2
    C = mass * alpha**2
    t, r = (Q(str(params[key])) for key in ("thermal_noise", "output_noise"))
    signals = thermal(q)
    devices = {}
    results = {}
    runs = {}
    for mode, keys in LAYOUTS.items():
        samples = {}
        for name, grid in zip(keys, schedule(T, d, mode), strict=True):
            if grid is None:
                a = sample(signals[name], t)
            else:
                if grid not in runs:
                    runs[grid] = increment(T, grid, U, C, nu, k)
                a = sample(runs[grid], r)
            a["grid"] = grid.array() if grid is not None else None
            devices[name] = a
            samples[name] = saved(a)
        results[mode] = resolve(T, d, mode, samples)

    # These independent source integrals are for checking the synthetic
    # experiment after inversion. The decoder receives none of them.
    x, y, z = deviations(d, g, q["drag"], q["viscous"], q["solid"])
    positive(-x, "空間誤差の絶対値")
    positive(y, "時間誤差")
    positive(-z, "反復誤差の絶対値")
    measured = q["storage"] + q["exterior"] - q["work"] + runs[d]
    truth = {key: q[key] for key in HEATS}
    truth.update(dict(zip(DEFECTS, (x, y, z), strict=True)))
    truth.update({"increment": runs[d], "reading": measured, "size": -x + y - z})
    closure = measured - (q["total"] + x + y + z)
    truth["closure"] = confirm(closure, "八項収支")
    truth["discrepancy"] = confirm(runs[d] - (x + y + z), "三誤差と停止増分")
    for out in results.values():
        check_inverse(out, truth)
    return {
        "format": "kasumi-arc-survey-1",
        "bits": bits,
        "grid": d.array(),
        "thermal_noise": I(t),
        "output_noise": I(r),
        "factors": g,
        "retained_half": (T / (T + d.n)) ** d.j <= Q(1, 2),
        "signals": devices,
        "tables": {
            mode: measurements(mode, str(T), devices).decode("utf-8-sig")
            for mode in LAYOUTS
        },
        "budget": truth,
        "recovery": results,
    }


def survey(params, state, q, bits):
    for b in sorted({bits, 384, 640, 896}):
        if b < bits:
            continue
        with precision(b):
            try:
                return measure(params, state, q, b)
            except (Resolution, ZeroDivisionError) as exc:
                why = str(exc)
    raise ValueError(why + " 比較計算の時間分割数と物性を確認してください。")
