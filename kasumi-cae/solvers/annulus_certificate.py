"""Check the Mach-two annulus record against the polynomial barriers.

All calculations here use rational arithmetic, including logarithm tails
and conversion of the recorded binary64 values. Lean proves box_two and
the observation bound. File reading and replay run outside the kernel.
"""

import hashlib
import json
import sys
from fractions import Fraction as Q
from pathlib import Path

from .field_certificate import (
    GRID,
    barriers,
    ceiling,
    check,
    field_box,
    read_polynomial,
    sample_errors,
)

POLY = Path(__file__).resolve().parents[2] / "research/examples/medium_ann_poly.lean"
T = Q(5, 4)
EPS = Q(1, 10**6)
L, A = Q(1, 8), Q(1, 4)


def _fields(x, s, w):
    # At theta=0 and w >= 0 the first five fields are nondecreasing in
    # both x and s. The last field is nonincreasing in both.
    rho = 4 * s / 5
    label = T**6 * x * rho * w
    return {
        "r": T**2 * x,
        "rho": T**2 * rho,
        "pressure": T**4 * 2 * s**2 / 5,
        "u": T * (w + 2 * x),
        "axial": (label + label**2 / 2) / 8,
        "gradient": -3 * T**4 * x * rho * (1 + label) / 4,
    }


def field_bounds(polys, h):
    return field_box(polys, h, _fields)


def log_ratio(z, upper):
    """Bound log(z) using 32 odd terms and a geometric majorant."""
    if not 1 <= z <= 3:
        raise ValueError("log ratio outside the calibrated range")
    y = (z - 1) / (z + 1)
    lower = 2 * sum(y**i / i for i in range(1, 64, 2))
    return lower + (2 * y**65 / (65 * (1 - y**2)) if upper else 0)


def _side(b, other, pressure, upper):
    # Form one endpoint at a time. b is the near bound for increasing
    # quantities, other for decreasing quantities. pressure opposes stress.
    q2, far = T**4 * b**2, T**4 * other**2
    H, Hopp = 2 * b**2 * T**3, 2 * other**2 * T**3

    def band(lo, hi, rho, alpha, viscosity):
        # The log ratio and reciprocal difference decrease with q².
        def diff(base):
            return 1 / (base + 2 * lo) - 1 / (base + 2 * hi)

        ratio = log_ratio((far + 2 * hi) / (far + 2 * lo), upper) / 2
        gap = diff(far)
        inertia = rho * (6 * b**2 * T**2 * ratio - Hopp**2 * diff(q2) / 2)
        weight = alpha * ratio + 2 * viscosity * gap
        return inertia + H * weight, H**2 * alpha * ratio, 2 * H**2 * viscosity * gap

    T0 = -pressure
    Tm = T0 + band(0, L / 2, 1, Q(1, 4), Q(1, 32))[0]
    liquid, drag, shear = band(0, L, 1, Q(1, 4), Q(1, 32))
    TL = T0 + liquid
    solid, _, visc = band(L, L + A, 3, 0, Q(1, 16))
    # Potential difference for G=2 and T>1. The log of the current
    # radius ratio is subtracted, so use the opposite logarithm bound.
    ref = other**2 + 2 * L
    elastic = (
        log_ratio(1 + 2 * A / ref, upper)
        - log_ratio(1 + 2 * A / (q2 + 2 * L), not upper)
        + (T**4 - 1) * b**2 * (1 / (far + 2 * L) - 1 / (far + 2 * (L + A)))
    )
    return {
        "shock": T**7 / 16,
        "drag": drag,
        "liquid": shear,
        "solid": visc,
        "slip": Q(3, 16),
    }, {
        "T0": T0,
        "Tm": Tm,
        "TL": TL,
        "TO": TL + solid + elastic,
        "gamma": Q(3, 8),
        "s": Q(1, 2),
    }


def report(raw, source):
    data = json.loads(raw)
    if (
        data["mach"] != 2
        or data["time"] != T
        or data["bits"] != 112
        or data["steps"] != 512
        or data["noise"] != float(EPS)
    ):
        raise ValueError(
            "expected the 512-step Mach-two annulus at t=5/4 with noise 1e-6"
        )
    text = source.decode("utf-8")
    polys = [read_polynomial(text, key, 16) for key in ("xl", "xu", "sl", "su")]
    errors, fields = sample_errors(data["samples"], field_bounds, polys)
    lo, hi, sl, su = barriers(polys, Q(1))
    wall = {
        "b": (lo, hi),
        "P": (2 * sl**2 / 5, 2 * su**2 / 5),
        "q": fields["r"],
        "wallP": fields["pressure"],
    }
    budget = data["budget"]
    wall_error = {k: ceiling(check(k, budget[k], v)) for k, v in wall.items()}
    for k, sample in (("q", "r"), ("wallP", "pressure")):
        a, b = budget[k], data["samples"][-1][sample]
        if max(a["lo"], b["lo"]) > min(a["hi"], b["hi"]):
            raise ValueError(f"disjoint wall and gas readings for {k}")
    heat_lo, tap_lo = _side(lo, hi, wall["wallP"][1], False)
    heat_hi, tap_hi = _side(hi, lo, wall["wallP"][0], True)
    heat = {k: check(k, budget[k], (v, heat_hi[k])) for k, v in heat_lo.items()}
    taps = data["probes"]
    obs = {k: check(k, taps[k], (v, tap_hi[k])) for k, v in tap_lo.items()}

    # Interpret the recorded centers as measurements with a common noise
    # bound. The inverse theorem uses the exact geometry, including H.
    force, slip = (Q(taps[k]["rk"]) for k in ("gamma", "s"))
    if max(obs.values()) > EPS or slip <= EPS:
        raise ValueError("observations do not satisfy the inverse theorem")
    radial = 2 * EPS * (2 * hi**2 * T**3)
    sleeve = EPS * (abs(force) + abs(slip) + EPS)
    return {
        "theorem": "Kasumi.FreeBoundary.Medium.Annulus.box_two",
        "recordSha256": hashlib.sha256(raw).hexdigest(),
        "polynomialsSha256": hashlib.sha256(source).hexdigest(),
        "absoluteErrorUnit": "1e-16",
        "samples": GRID + 1,
        "sampleMax": errors,
        "wall": wall_error,
        "heat": {k: ceiling(v) for k, v in heat.items()},
        "heatSum": ceiling(sum(heat.values())),
        "probeCenters": {k: ceiling(v) for k, v in obs.items()},
        "inverseKnownGeometry": {
            "theorem": "Kasumi.FreeBoundary.Medium.Annulus.identified",
            "noise": "1e-6",
            "radialHeatSum": ceiling(radial),
            "sleeve": ceiling(sleeve),
            "fiveHeatSum": ceiling(radial + sleeve),
        },
        "overlappingIntervals": (GRID + 1) * len(errors)
        + len(wall)
        + len(heat)
        + len(obs),
    }


if __name__ == "__main__":
    print(
        json.dumps(
            report(sys.stdin.buffer.read(), POLY.read_bytes()), indent=2, sort_keys=True
        )
    )
