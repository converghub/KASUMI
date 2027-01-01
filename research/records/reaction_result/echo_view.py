"""Build a self-contained cross-section viewer from elastic_echo's two runs."""

import json
import sys
from decimal import ROUND_CEILING, ROUND_FLOOR, Decimal, localcontext
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
POSITIONS = ("left", "driver", "contact", "surface", "front")
HEAT = ("shock", "drag", "fluid", "solid", "slip")


def pair(values):
    lo, hi = map(Decimal, values)
    if not (lo.is_finite() and hi.is_finite() and lo <= hi):
        raise ValueError(f"Invalid interval {values}")
    return lo, hi


def interval(values, places=8):
    """Use binary floats for plots and navigation, decimals for bounds."""
    lo, hi = values
    step = Decimal(1).scaleb(-places)
    a = lo.quantize(step, rounding=ROUND_FLOOR)
    b = hi.quantize(step, rounding=ROUND_CEILING)
    label = "0" if a == b == 0 else f"[{a:f}, {b:f}]".replace("-", "−")
    return {"mid": float((lo + hi) / 2), "text": label}


def position(frame, name):
    values = pair(frame[name])
    if name != "front":
        return values
    # Undisturbed material ahead of the shock. Gas has twice the
    # reference length per unit mass of water. The map is increasing.
    return tuple(x + max(0, x - Decimal("0.5")) for x in values)


def terminal(run, key):
    if key == "impact":
        return pair(run[key])
    frame = run["frames"][-1]
    if key == "thermal":
        return pair(frame[key])
    if key in HEAT:
        return pair(frame["heat"][key])
    return position(frame, key)


def difference(data, key):
    a, b = (terminal(run, key) for run in (data["active"], data["passive"]))
    return a[0] - b[1], a[1] - b[0]


def signed(values, places):
    """Classify the original endpoints before rounding or conversion to floats."""
    lo, hi = values
    if lo > 0:
        direction = "up"
        places = max(places, 1 - lo.adjusted())
    elif hi < 0:
        direction = "down"
        places = max(places, 1 - hi.adjusted())
    else:
        direction = "zero" if lo == hi else "uncertain"
    return {"direction": direction, "text": interval(values, places)["text"]}


def heat_changes(data):
    changes = data["change"]
    values = {k: pair(changes["heat"][k]) for k in HEAT}
    values["thermal"] = pair(changes["thermal"])
    for key, (lo, hi) in values.items():
        low, high = difference(data, key)
        if hi < low or high < lo:
            raise ValueError(f"Inconsistent terminal difference for {key}")
    # A common symmetric scale for all five channels. The thermal balance
    # includes drive work and is reported separately without this multiplier.
    series = {k: tuple(v.scaleb(9) for v in values[k]) for k in HEAT}
    largest = max(abs(v) for endpoints in series.values() for v in endpoints)
    axis = largest.quantize(
        Decimal(1).scaleb(largest.adjusted() - 1), rounding=ROUND_CEILING
    ) or Decimal(1)
    heat = {}
    for key, (lo, hi) in series.items():
        heat[key] = {
            **signed((lo, hi), 3),
            "lower": float(lo / axis),
            "upper": float(hi / axis),
        }
    return {
        "heat": heat,
        "axis": f"{axis:f}",
        "thermal": signed(values["thermal"], 11),
    }


def case(run, n):
    if len(run["frames"]) != n + 1:
        raise ValueError("Expected a frame at each time node")
    lo, hi = pair(run["curl"]["time"])
    if not lo <= Fraction(1, 16) <= hi:
        raise ValueError("Expected curl measured at 1/16")
    arrival = pair(run["impact"])
    frames = []
    for i, frame in enumerate(run["frames"]):
        lo, hi = pair(frame["time"])
        t = Fraction(i, n)
        if not lo <= t <= hi:
            raise ValueError(f"Frame {i} does not enclose time {i}/{n}")
        values = {k: interval(position(frame, k)) for k in POSITIONS}
        values["phase"] = -1 if t < arrival[0] else 1 if t > arrival[1] else 0
        values["heat"] = {k: interval(pair(frame["heat"][k])) for k in HEAT}
        for k in ("thermal", "spent"):
            values[k] = interval(pair(frame[k]))
        frames.append(values)
    return {
        "gain": str(Fraction(run["gain"])),
        "frames": frames,
        "impact": interval(arrival, 11),
        "curl": {k: interval(pair(run["curl"][k])) for k in ("ahead", "behind")},
        "normal": interval(pair(run["normalResidual"])),
        "residual": interval(pair(run["energyResidual"])),
    }


def shock_certificate(data):
    cert = data["shockCertificate"]
    n = data["cells"]
    wave = list(map(Fraction, data["wave"]))
    m = len(wave) - 1
    if m < 1 or not all(2 <= v <= 3 for v in wave):
        raise ValueError("Invalid incoming wave")
    if cert["checkedNodes"] != n + 1:
        raise ValueError("Expected checks at all time nodes")
    advance, heat = pair(cert["terminalAdvance"]), pair(cert["terminalHeat"])
    # Compare in mass coordinates. position(frame, "front") has already
    # applied the gas reference stretch and would double the advance.
    on, off = (pair(data[k]["frames"][-1]["front"]) for k in ("active", "passive"))
    if advance[0] > on[1] - off[0] or advance[1] < on[0] - off[1]:
        raise ValueError("Inconsistent mass-coordinate advance")
    lo, hi = difference(data, "shock")
    if max(lo, heat[0], advance[0] / 100) > min(hi, heat[1], 109 * advance[1] / 1000):
        raise ValueError("Inconsistent shock heat certificate")
    info = {
        "wave": [str(x) for x in wave],
        "nodes": cert["checkedNodes"],
        "advance": signed(tuple(x.scaleb(6) for x in advance), 6),
        "heat": signed(tuple(x.scaleb(9) for x in heat), 6),
    }
    if not Fraction(data["active"]["gain"]):
        if (
            cert["onset"] is not None
            or cert["labelAtOnset"] is not None
            or any(advance + heat)
        ):
            raise ValueError("Zero gain cannot advance the shock")
        return info

    # Integrate the piecewise linear wave exactly up to the propagation
    # delay, including a possible fractional segment at the upper limit.
    lag = Fraction(1, 5)
    label = Fraction(0)
    for j in range(m):
        a, b = wave[j], wave[j + 1]
        length = min(Fraction(1, m), lag - Fraction(j, m))
        if length <= 0:
            break
        label += length * (a + (b - a) * m * length / 2)
    onset = lag + label
    if Fraction(cert["onset"]) != onset or Fraction(cert["labelAtOnset"]) != label:
        raise ValueError("Inconsistent onset and wave")
    if advance[0] <= 0 or heat[0] <= 0:
        raise ValueError("Expected a positive terminal gain")
    half = Fraction(1, 2)
    info.update(
        onset=str(onset),
        label=str(label),
        phase="水中" if label < half else "水面" if label == half else "気体中",
        nextNode=int(n * onset) + 1,
    )
    return info


def extract(data):
    n = data["cells"]
    if type(n) is not int or n <= 0:
        raise ValueError("Expected a positive mesh size")
    if Fraction(data["passive"]["gain"]) != 0:
        raise ValueError("The comparison must use zero gain")
    with localcontext() as ctx:
        ctx.prec = 100
        runs = {k: case(data[k], n) for k in ("active", "passive")}
        changes = {}
        for k in (*POSITIONS, "impact", "shock"):
            changes[k] = interval(difference(data, k), 11)
        return {
            "cells": n,
            "beta": str(Fraction(data["beta"])),
            **runs,
            "changes": changes,
            "heatChanges": heat_changes(data),
            "certificate": shock_certificate(data),
        }


def page(path=ROOT / "echo.json"):
    record = json.dumps(
        extract(json.loads(path.read_text())), separators=(",", ":"), allow_nan=False
    )
    return (
        (ROOT / "echo_view.html.in")
        .read_text()
        .replace("__RECORDS__", record.replace("<", r"\u003c"))
    )


if __name__ == "__main__":
    print(page(*map(Path, sys.argv[1:])), end="")
