"""Incremental normal work in the thermal release experiments.

The underlying axial release fixes the fronts, shock input and tangential
scattering. Two opposed half masses have incremental speeds -q, q and
loads -p, p. The remaining heat sets both p and the six-ray relaxation
rate. All bounds below refer to this reduced mode and fixed base release.
"""

import argparse
import json
from fractions import Fraction as Q
from itertools import pairwise

from . import release
from . import thermal_rays as rays
from .cubic_flux import rational
from .impact_interval import I, precision
from .transmission import _text

PROBE_TIME = Q(1, 16)
UNIT_GAIN = I(1)


def _intersect(a, b):
    lo, hi = max(a.lo, b.lo), min(a.hi, b.hi)
    if lo > hi:
        raise ArithmeticError("独立な包絡区間が交わりません。")
    return I(lo, hi)


def _gross(shock, energy, losses):
    # Two independent representations of G, valid at any common time.
    return _intersect(shock + losses, shock + rays.E0 - energy)


def _thermal(gross, speed):
    # q <= t G/8 and 0 <= G < 1 imply q²/2 <= G/128.
    return _intersect(gross - speed**2 / 2, I(127 * gross.lo / 128, gross.hi))


def _step_heat(tube, axial, end, h, heat, slip, speed):
    # The full slab contains every partial path, including a crossing
    # of the water shock arrival. The first pass uses only k <= 1/16.
    shock = I(axial.at(end - h).lo, axial.at(end).hi)
    upper = sum(rays._heat(tube, tube[:, :, -1], (rays.COLD[0], rays.S // 16), slip))
    gross = _gross(shock, rays._energy(tube), sum(heat) + I(0, upper.hi))
    # q' lies between 0 and G/8 throughout this step. Both integrated
    # upper bounds hold simultaneously, including at the endpoints.
    qbox = I(speed.lo, min(speed.hi + h * gross.hi / 8, end * gross.hi / 8))
    return _thermal(gross, qbox)


def _sample(t, axial, branch, cells, heat, speed, shift, work, gain=UNIT_GAIN):
    thin = branch["thin_layer"]
    after = I(max(0, t - axial.hit.hi), max(0, t - axial.hit.lo))
    surface = (
        Q(thin["initial_surface"]) + rays._interval(thin["surface_velocity"]) * after
    )
    contact = t * rays._interval(branch["interface_displacement"])
    shock = axial.shock if t == 1 else axial.at(t)
    total = {"shock": shock, **dict(zip(rays.CHANNELS, heat, strict=True))}
    gross = _gross(shock, rays._energy(cells), sum(heat))
    kinetic = speed**2 / 2
    _intersect(kinetic, work)
    theta = _thermal(gross, speed)
    return {
        "time": str(t),
        "heat": {key: _text(value) for key, value in total.items()},
        "gross": _text(gross),
        "theta": _text(theta),
        "kinetic": _text(kinetic),
        "speed": _text(speed),
        "shift": _text(shift),
        "pressure_increment": _text(theta / 16),
        "rate": _text((1 + gain * theta) / 32),
        "surface": _text(surface - shift),
        "contact": _text(contact + shift),
    }


def _window(left, right, velocity, gain):
    """Enclose every time between adjacent observations (piston_window).

    The surface travels left. For the contact and remaining heat, the
    bounds use monotonicity of the terms in each difference separately.
    """

    def increasing(a, b):
        return I(Q(a[0]), Q(b[1]))

    time = I(Q(left["time"]), Q(right["time"]))
    fields = {
        key: increasing(left[key], right[key])
        for key in ("gross", "speed", "shift", "kinetic")
    }
    fields["surface"] = increasing(right["surface"], left["surface"])
    fields["contact"] = velocity * time + fields["shift"]
    fields["theta"] = _thermal(fields["gross"], fields["speed"])
    fields["pressure_increment"] = fields["theta"] / 16
    fields["rate"] = (1 + gain * fields["theta"]) / 32
    for key in left["heat"]:
        fields[key] = increasing(left["heat"][key], right["heat"][key])
    return {key: _text(value) for key, value in fields.items()}


def _time_errors(history, branch, gain, observation):
    """Use the printed bounds, including their outward decimal rounding."""
    velocity = rays._interval(branch["interface_displacement"])
    queries = [(Q(sample["time"]), sample) for sample in observation.values()]
    widest = {}
    for left, right in pairwise(history):
        values = _window(left, right, velocity, gain)
        for key, (lo, hi) in values.items():
            widest[key] = max(widest.get(key, Q(0)), Q(hi) - Q(lo))
        for t, sample in queries:
            if Q(left["time"]) <= t <= Q(right["time"]) and "meters" not in sample:
                sample["time_interval"] = [left["time"], right["time"]]
                sample["meters"] = values
    return {key: _text(I(width / 2))[1] for key, width in widest.items()}


def _speed_bounds(axial, t, speed):
    # piston_floor uses only the strictly positive solid shock contribution.
    return _intersect(speed, I(127 * axial.solid.lo * t**2 / 2048, t / 8))


def _shift_bounds(axial, t, shift):
    return _intersect(shift, I(127 * axial.solid.lo * t**3 / 6144, t**2 / 16))


def _curl(axial, lag, shift):
    """Differentiate water velocity in the two current axial coordinates."""
    origin = axial.front * PROBE_TIME
    y = 1 + 2 * origin
    if not (
        Q("0.87") < y.lo <= y.hi < Q("0.925")
        and PROBE_TIME < axial.hit.lo
        and 0 < axial.stretch.lo <= axial.stretch.hi < 1
        and shift.lo >= 0
    ):
        raise ArithmeticError("増分運動の渦度が保証範囲を外れています。")
    # The two affine pieces of the base placement meet at X.
    # The opening adds (1+4X)*shift to both and 4*shift to both stretches.
    slope = lag.curl(y)["hot"]
    if slope.hi > Q(-1, 16):
        raise ArithmeticError("渦度の包絡が材料座標での傾き上限と整合しません。")

    # spatial_curl_drop: for positive gain the material slope becomes less
    # negative. At zero gain the two rate histories coincide. Geometry
    # alone gives a lower bound on the total drop
    # in magnitude, even when separate vorticity intervals overlap.
    def reduction_lower(stretch):
        return _text((-slope) * 4 * shift / (stretch * (stretch + 4 * shift)))[0]

    return {
        "time": str(PROBE_TIME),
        "reduction_lower": {
            "left": reduction_lower(I(1)),
            "right": reduction_lower(axial.stretch),
        },
        "shift": _text(shift),
        "origin": _text(origin),
        "position": _text(origin + (1 + 4 * origin) * shift),
        "slope": _text(slope),
        "left": _text(slope / (1 + 4 * shift)),
        "right": _text(slope / (axial.stretch + 4 * shift)),
    }


def _gain(value):
    if value == "all":
        return I(0, 1)
    g = rational(value)
    if not 0 <= g <= 1:
        raise ValueError("熱帰還の係数は0〜1の有理数または all を指定してください。")
    return I(g)


def solve(cells=256, *, point=None, profile=None, gain="1", intermediate=None):
    """Return n+1 nodal observations and whole-slab shear error bounds.

    ray_radius bounds the error about each space-time box midpoint.
    time_radius covers each meter about the midpoint of its step box,
    including steps crossing the impact. A point or profile includes that
    box and its time_interval. At shared time nodes we use the earlier step.
    rate_drop bounds k_without_work(1) - k_with_work(1).
    curl uses the moving shock position and both spatial traces at t=1/16.
    reduction_lower compares their magnitudes with the same heated model
    with the relative normal mode held fixed.
    """
    point, profile = rays._validate_observation(cells, point, profile)
    with precision(256):
        beta = _gain(gain)
        if intermediate is None:
            branch = release.solve()["direct"]
        elif intermediate == "all":
            branch = release.solve()["split_family"]
        else:
            branch = release.solve(intermediate)["split"][0]
        return _solve(
            cells, rays._axial(branch), branch, point=point, profile=profile, gain=beta
        )


def _solve(n, axial, branch, *, capture=None, point=None, profile=None, gain=UNIT_GAIN):
    h = Q(1, n)
    b = axial.pressure / (1 + axial.pressure)
    fraction = rays._fixed(b)
    slip = b * (1 - b)
    cells, nodes = rays._pulse(n)
    heat = [I(0)] * 4
    width = 0
    speed = shift = work = I(0)
    lag = rays._Lag(I(0), I(0), I(0), I(0))
    history = [_sample(0, axial, branch, cells, heat, speed, shift, work, gain)]
    observation = {}

    def observe(j, tube):
        # Only use nodes at the right end of this step. Off-grid times
        # require the complete space-time enclosure, including both edges.
        def sample(t):
            return (cells, nodes) if t * n == j else (tube, None)

        if point is not None and j - 1 < point[0] * n <= j:
            t, x = point
            observation["point"] = {
                "time": str(t),
                "x": str(x),
                **rays._sample(*sample(t), x),
            }
        if profile is not None and j - 1 < profile * n <= j:
            observation["profile"] = {
                "time": str(profile),
                "x": [str(Q(i, n)) for i in range(n + 1)],
                **rays._profile(*sample(profile)),
            }

    observe(0, None)
    for j in range(1, n + 1):
        end = j * h
        tube = rays._tube(cells, fraction, rays.S)
        width = max(width, int((tube[1] - tube[0]).max()))
        theta = _step_heat(tube, axial, end, h, heat, slip, speed)
        k = rays._fixed((1 + gain * theta) / 32)
        cells, nodes, out = rays._advance(
            cells, nodes, rays._increment(tube, k), fraction, rays.S
        )
        observe(j, tube)
        if capture is not None:
            capture(j, tube, cells, nodes, k)
        heat = [
            a + x for a, x in zip(heat, rays._heat(tube, out, k, slip), strict=True)
        ]
        # q'=2p=theta/8. Integrating twice uses the nonnegative
        # triangular weight (end - t). Integrate 2p*q separately
        # over a rectangle covering both endpoint speeds.
        pressure = theta / 16
        acceleration = theta / 8
        start = end - h
        if start < PROBE_TIME:
            # The same slab bounds enclose every prefix of this step,
            # including a probe between two consecutive time nodes.
            lag = lag.advance(start, min(end, PROBE_TIME), k)
            if PROBE_TIME <= end:
                dt = PROBE_TIME - start
                opening = shift + dt * speed + (dt**2 / 2) * acceleration
                curl = _curl(axial, lag, _shift_bounds(axial, PROBE_TIME, opening))
        next_speed = _speed_bounds(axial, end, speed + h * acceleration)
        work += h * 2 * pressure * I(speed.lo, next_speed.hi)
        shift = _shift_bounds(axial, end, shift + h * speed + (h**2 / 2) * acceleration)
        speed = next_speed
        history.append(
            _sample(end, axial, branch, cells, heat, speed, shift, work, gain)
        )

    report = rays._report(cells, nodes, heat, axial, width)
    kinetic = speed**2 / 2
    # Evaluate residual heat by channel quadrature less integrated work,
    # so the two appearances of the kinetic energy do not cancel by design.
    remaining = axial.shock + sum(heat) - work
    balance = (
        axial.change
        + rays._energy(cells)
        - rays.E0
        + kinetic
        + remaining
        - axial.supply
    )
    if not balance.lo <= 0 <= balance.hi:
        raise ArithmeticError("法線増分の仕事を含むエネルギー収支を包絡できません。")
    # Removing work changes the input to the shear problem by at most
    # K(1). The input estimate bounds the energy change by 3 K(1)/4,
    # while the direct final temperature reduction is exactly K(1).
    drop = gain * I(kinetic.lo / 128, 7 * kinetic.hi / 128)
    return {
        "cells": n,
        "gain": _text(gain),
        "branch": "split" if "compression" in branch["waves"] else "direct",
        "intermediate": branch["y"],
        "pressure": _text(axial.pressure),
        "impact_time": _text(axial.hit),
        "axial_change": _text(axial.change),
        "axial_supply": _text(axial.supply),
        **{
            k: report[k]
            for k in ("mass", "energy", "contact", "max_slab_width", "max_node_width")
        },
        "ray_radius": _text(I(Q(width, 2 * rays.S)))[1],
        "traction_radius": _text(I(Q(width, rays.S)))[1],
        "work": _text(work),
        "work_balance": _text(kinetic - work),
        "balance": _text(balance),
        "rate_drop": _text(drop),
        "curl": curl,
        "history": history,
        "time_radius": _time_errors(history, branch, gain, observation),
        **observation,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--cells", type=int, default=256, help="各特性座標と時刻の分割数"
    )
    parser.add_argument(
        "--point",
        nargs=2,
        metavar=("TIME", "X"),
        help="時刻と各層の左端からの正規化座標（0〜1）",
    )
    parser.add_argument(
        "--profile", metavar="TIME", help="各層の時刻断面を出力（0〜1）"
    )
    parser.add_argument(
        "--intermediate",
        help="二波解の伸び（0.600〜0.601）または全区間 all。省略時は直接波",
    )
    parser.add_argument(
        "--gain", default="1", help="熱帰還の係数（0〜1）または全区間 all"
    )
    args = parser.parse_args()
    try:
        data = solve(
            args.cells,
            point=args.point,
            profile=args.profile,
            gain=args.gain,
            intermediate=args.intermediate,
        )
    except (ArithmeticError, ValueError) as exc:
        parser.error(str(exc))
    print(json.dumps(data, separators=(",", ":")))


if __name__ == "__main__":
    main()
