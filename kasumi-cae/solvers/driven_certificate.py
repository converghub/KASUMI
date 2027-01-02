"""Replay box_two for the Mach-two record without running an ODE solver.

Lean proves the four polynomial barriers on the full interval. This Python
reader and its rational endpoint calculations, including conversion of the
saved binary64 values, are outside the Lean kernel.
"""

import hashlib
import json
import sys
from fractions import Fraction as Q
from pathlib import Path

from .field_certificate import (
    GRID,
    ceiling,
    check,
    field_box,
    read_polynomial,
    sample_errors,
)

POLY = Path(__file__).resolve().parents[2] / "research/examples/medium_acc_poly.lean"


def coefficients(source, name):
    return read_polynomial(source, name, 19)


def _fields(x, s, w):
    # t=1, K=5/4, z=1/2. At fixed w>=0 all scalar fields are increasing
    # in x or s except curl, which decreases. Sort both evaluations below.
    rho = 4 * s / 5
    label = rho * w
    return {
        "x": x,
        "rho": rho,
        "pressure": 2 * s**2 / 5,
        "u": w + 2 * x,
        "transverse": (label + label**2) / 16,
        "curl": -rho * (1 + 2 * label) / 4,
    }


def field_bounds(polys, h):
    return field_box(polys, h, _fields)


def report(raw, source):
    data = json.loads(raw)
    interval = data["contactInterval"]
    if (
        data["mach"] != 2
        or data["time"] != 1
        or data["bits"] != 112
        or data["steps"] != 512
        or data["validContact"] is not True
        or not interval
        or interval["start"] != 1 / 2
        or len(data["samples"]) != GRID + 1
    ):
        raise ValueError("expected the 512-step Mach-two record with t in [1/2,1]")
    text = source.decode("utf-8")
    polys = [coefficients(text, key) for key in ("xl", "xu", "sl", "su")]
    errors, fields = sample_errors(data["samples"], field_bounds, polys)

    # Both the surface and the last gas sample are at h=1. The pressure
    # minimum over the window occurs at t=1/2 and J is smallest at t=1.
    wall = {}
    for key, field in (("b", "x"), ("wallP", "pressure")):
        item = data["budget"][key]
        wall[key] = ceiling(check(key, item, fields[field]))
        # P is evaluated as S²/(2K) in the budget and (S/K)S/2 in the
        # field. Both interval expressions must contain the same pressure
        # even when the two binary64 results differ by a rounding step.
        end = data["samples"][-1][field]
        if max(item["lo"], end["lo"]) > min(item["hi"], end["hi"]):
            raise ValueError(f"disjoint wall and gas readings for {key}")
    b, p = fields["x"], fields["pressure"]
    if p[0] <= 4 * b[1] or b[1] >= 1:
        raise ValueError("liquid pressure or bar Jacobian may vanish")

    # Integrate t^5 on [1/2,1]. The material coefficients fix the four
    # branch powers at t=1 to j*b*P/10 and the shock power to 1/2.
    factor = (1 - Q(1, 2) ** 6) / 6
    heat = {"shock": (factor / 2,) * 2}
    for j, suffix in enumerate("ABCD", 1):
        heat["damper" + suffix] = tuple(factor * j * b[k] * p[k] / 10 for k in (0, 1))
    heat_errors = {
        key: check(key, interval["budget"][key], bounds) for key, bounds in heat.items()
    }
    return {
        "theorem": "Kasumi.FreeBoundary.Medium.Driven.box_two",
        "recordSha256": hashlib.sha256(raw).hexdigest(),
        "polynomialsSha256": hashlib.sha256(source).hexdigest(),
        "absoluteErrorUnit": "1e-16",
        "samples": GRID + 1,
        "sampleMax": errors,
        "wall": wall,
        "heatWindow": [0.5, 1],
        "heat": {k: ceiling(v) for k, v in heat_errors.items()},
        "heatSum": ceiling(sum(heat_errors.values())),
        "overlappingIntervals": (GRID + 1) * len(errors) + len(wall) + len(heat),
    }


if __name__ == "__main__":
    print(
        json.dumps(
            report(sys.stdin.buffer.read(), POLY.read_bytes()), indent=2, sort_keys=True
        )
    )
