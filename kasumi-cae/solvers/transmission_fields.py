"""Longitudinal fields for the two transmissions at incident pressure 4.

The comparison uses the same material label X and the same fraction of
each physical transit time. At a discontinuity the representative is the
left trace. A front-location interval can straddle the queried label, so
only the *placement* has a uniform pointwise error bound. L1 is measured
in reference length, per unit reference cross section.
"""

import argparse
import json
from fractions import Fraction as Q
from itertools import pairwise

from . import transmission as tr
from .cubic_flux import rational
from .impact_interval import I, precision

_LEFT, _RIGHT = -1, 2


def _read(pair):
    return I(*map(Q, pair))


def _state(m, p, u):
    j = tr._stretch(m, p)
    energy = 1 / j + m.mu * (j**2 - 1) ** 2 / 3 + m.rho * u**2 / 2
    return {
        "pressure": tr._text(p),
        "velocity": tr._text(u),
        "stretch": tr._text(j),
        "momentum": tr._text(m.rho * u),
        "energy": tr._text(energy),
    }


def _track(x, y):
    """Enclosures at progress 0 and 1 of an affine path."""
    return [tr._text(x), tr._text(y)]


def _error(track):
    return max(_read(pair).width / 2 for pair in track)


def _slab(states, order, fronts, start, end, water):
    # Use the *printed* intervals throughout. Each trial value is the
    # rational midpoint, without a second rounding to decimal or float.
    # The radius of an affine track never exceeds its endpoint maximum.
    widths = [_error(f) for f in fronts]
    anchors = _track(water * start, water * end)
    errors = {}
    for key in states[order[0]]:
        levels = [_read(states[s][key]) for s in order]
        # Rewrite as a left baseline plus jumps times half-line indicators.
        # Each jump error applies over at most the domain length. Indicator
        # mismatch costs at most the shift times the absolute trial jump,
        # including when a front is outside the observation window.
        length = _RIGHT - _LEFT
        total = length * levels[0].width / 2
        for (l, r), shift in zip(pairwise(levels), widths, strict=True):
            total += length * (l.width + r.width) / 2 + abs(r.mid - l.mid) * shift
        errors[key] = total
    return {
        "time": _track(start, end),
        "position_at_zero": anchors,
        "states": order,
        "fronts": fronts,
        "front_error_upper": [tr._text(I(x))[1] for x in widths],
        "l1_upper": {key: tr._text(I(e))[1] for key, e in errors.items()},
        # Integrate J from the moving gas/water contact at reference X=0.
        "placement_upper": tr._text(I(_error(anchors) + errors["stretch"]))[1],
    }


def solve():
    """All times up to, and including, the first return to the waterline."""
    src = tr.solve("4")
    with precision(256):
        p, q, r = I(Q(src["p"])), _read(src["q"]), _read(src["r"])
        water, solid = _read(src["water_velocity"]), _read(src["solid_velocity"])
        tau, end = _read(src["tau"]), _read(src["T"])
        sg = _read(src["waves"]["gas_reflected"]["speed"])
        ss = _read(src["waves"]["solid_transmitted"]["speed"])
        zero, one = I(0), I(1)
        states = {
            "gas_p": _state(tr.GAS, p, tr._jump(tr.GAS, one, p)),
            "gas_q": _state(tr.GAS, q, water),
            "water_q": _state(tr.WATER, q, water),
            "water_1": _state(tr.WATER, one, zero),
            "water_r": _state(tr.WATER, r, solid),
            "solid_r": _state(tr.SOLID, r, solid),
            "solid_1": _state(tr.SOLID, one, zero),
        }
        # The water shock traverses exactly one unit in either direction.
        # Its normalized position is exact, even with uncertain durations.
        gw, ws = _track(zero, zero), _track(one, one)
        early = _slab(
            states,
            ["gas_p", "gas_q", "water_q", "water_1", "solid_1"],
            [_track(zero, -sg * tau), gw, _track(zero, one), ws],
            zero,
            tau,
            water,
        )
        late = _slab(
            states,
            ["gas_p", "gas_q", "water_q", "water_r", "solid_r", "solid_1"],
            [
                _track(-sg * tau, -sg * end),
                gw,
                _track(one, zero),
                ws,
                _track(one, one + ss * (end - tau)),
            ],
            tau,
            end,
            water,
        )
    return {
        "domain": [_LEFT, _RIGHT],
        "comparison": "Same phase progress. Use exact midpoints of printed intervals and affine interpolation of tracks. Left trace at equality.",
        "states": states,
        "phases": [early, late],
        "l1_upper": {
            k: max(early["l1_upper"][k], late["l1_upper"][k], key=Q)
            for k in early["l1_upper"]
        },
        "placement_upper": max(
            early["placement_upper"], late["placement_upper"], key=Q
        ),
    }


def _coordinate(value):
    if type(value) in (int, Q):
        value = str(value)
    return rational(value)


def query(phase, progress, label):
    """Enclose the trace at X. Return both possibilities near an uncertain shock."""
    f, x = _coordinate(progress), _coordinate(label)
    if type(phase) is not int or phase not in (1, 2):
        raise ValueError("phase は 1 または 2 です。")
    if not 0 <= f <= 1 or not _LEFT <= x <= _RIGHT:
        raise ValueError(
            "progress は [0,1]、label は [-1,2] の範囲で指定してください。"
        )
    report = solve()
    data, slab = report["states"], report["phases"][phase - 1]

    def at(track):
        a, b = map(_read, track)
        return I((1 - f) * a.lo + f * b.lo, (1 - f) * a.hi + f * b.hi)

    fronts = [at(track) for track in slab["fronts"]]
    names = slab["states"]
    possible = [
        s
        for i, s in enumerate(names)
        if (i == 0 or fronts[i - 1].lo < x) and (i == len(fronts) or x <= fronts[i].hi)
    ]
    trial = names[sum(z.mid < x for z in fronts)]
    levels = [_read(data[s]["stretch"]).mid for s in names]
    position = at(slab["position_at_zero"]).mid + levels[0] * x
    for (l, r), z in zip(pairwise(levels), fronts, strict=True):
        position += (r - l) * (max(x - z.mid, 0) - max(-z.mid, 0))
    error = Q(slab["placement_upper"])
    return {
        "phase": phase,
        "progress": str(f),
        "label": str(x),
        "time": tr._text(at(slab["time"])),
        "possible_states": possible,
        "enclosure": {
            key: [
                min((data[s][key][0] for s in possible), key=Q),
                max((data[s][key][1] for s in possible), key=Q),
            ]
            for key in data[trial]
        },
        "placement": tr._text(I(position - error, position + error)),
        "trial_state": trial,
        "trial": {k: str(_read(v).mid) for k, v in data[trial].items()},
        "trial_placement": str(position),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--point", nargs=3, metavar=("PHASE", "PROGRESS", "LABEL"))
    args = parser.parse_args()
    try:
        if args.point:
            phase, progress, label = args.point
            result = query(int(phase), progress, label)
        else:
            result = solve()
    except (ValueError, ArithmeticError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
