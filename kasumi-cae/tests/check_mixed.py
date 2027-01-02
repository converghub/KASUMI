"""Independent enclosure replay for the 13-component pulse.

Every supplied window must be strictly invariant over the step. Recompute
the coarse endpoint and a narrower Taylor endpoint with 192-bit dyadic
power series. Geometry moments use independent rational integrals. The
active transverse mass is an external input to be checked by the caller.
"""

import hashlib
import json
from fractions import Fraction as F

from tests import check_duo
from tests.check_duo_precision import (
    UNIT,
    ZERO,
    Series,
    add,
    dyadic,
    product,
    quotient,
)

KEYS = ("a", "b", "h", "x", "y", "c", *check_duo.KEYS[4:])


def _state(raw):
    if not isinstance(raw, list) or len(raw) != len(KEYS):
        raise ValueError("wrong pulse state dimension")
    return [dyadic(check_duo.decode(pair)) for pair in raw]


def _flow(state, coeff, degree, active):
    m, n, l, a, b, k, wind = (Series([v] + [ZERO] * (degree - 1)) for v in coeff)
    _, q, _, x, y, c = state[:6]
    reading = n * x + l * y + k * c
    r = wind - reading
    if r[0][0] <= 0:
        raise ValueError("compression is not certified")
    # Heat starts at zero and has nonnegative derivative. The actual
    # solution satisfies the smooth extension at all derivative orders.
    heat = sum(state[6:11])
    if degree == 1:
        heat = Series([tuple(max(0, t) for t in heat[0])])
    gain = 1 + heat
    mach = (3 * r + (9 * (r * r) + 16).sqrt()) / 4
    pressure = mach * r
    ratio = (mach * mach - 1) / (mach * mach + 2)
    det = m * l - n * n
    spring = a * q + b * (q * q) * q
    # Derive both projected damping rows from the four channel vectors.
    channels = ((4, 4), (4, 8), (4, 5), (0, 4))

    def resistance(v, w):
        def projection(j):
            return (
                sum(i[0] * i[j] for i in channels) * v
                + sum(i[1] * i[j] for i in channels) * w
            ) / 16

        return (gain * (projection(0) * x + projection(1) * y) + w * spring) / det

    return (
        x,
        y,
        c,
        -resistance(l, -n),
        pressure - resistance(-n, m),
        pressure if active else pressure.fixed(0),
        *(gain * (s * s) for s in (x + y, x + 2 * y, x + 5 * y / 4, y)),
        pressure * r * ratio / 2,
        mach * ratio,
        pressure * reading + r * (1 + pressure) / 2,
    )


def _series(values, coeff, order, active):
    # The recurrence (j+1)y[j+1] = F(y)[j] recovers normalized coefficients.
    state = [Series([v]) for v in values]
    for j in range(1, order + 1):
        rates = _flow(state, coeff, j, active)
        state = [
            Series((*u, quotient(d[-1], (j * UNIT,) * 2)))
            for u, d in zip(state, rates, strict=True)
        ]
    return state


def _frame(frame, state):
    if _state([frame[key] for key in KEYS]) != state:
        raise ValueError("frame does not match refined endpoint")


def _field(frame, modes, coeff):
    from tests.check_medium import by, plus, root, square, times

    for offset, name, slope in (
        (0, "positionRadius", "gradientRadius"),
        (3, "velocityRadius", "rateGradientRadius"),
    ):
        pairs = [frame[key] for key in KEYS[offset : offset + 3]]
        r, s, e = [(hi - low + 1) // 2 for low, hi in pairs]
        amplitude = abs(sum(pairs[2]) // 2)
        # The exponents beyond 112 bits are bounded by a single tick.
        value = e + F(amplitude, 1 << min(modes * (modes + 2), 112))
        derivative = 32 * e + F(amplitude, 1 << min(modes * (modes + 1), 117)) * 32
        for key, minimum in (
            (name, max(r + 2 * s, value)),
            (slope, max(2 * s, derivative)),
        ):
            if type(frame[key]) is not int or frame[key] < minimum:
                raise ValueError(f"understated material field bound {key}")

    m, n, l, a, b, k, wind = coeff
    state = [check_duo.decode(frame[key]) for key in KEYS]
    _, q, _, x, y, c = state[:6]
    energy = plus(
        by(F(1, 2), times(m, square(x))),
        times(n, x, y),
        by(F(1, 2), times(l, square(y))),
        by(F(1, 2), times(k, square(c))),
        by(F(1, 2), times(a, square(q))),
        by(F(1, 4), times(b, square(square(q)))),
    )
    net = plus(energy, *state[6:12], by(-1, state[12]))
    u = plus(times(n, x), times(l, y), times(k, c))
    r = tuple(max(0, t) for t in plus(wind, by(-1, u)))
    p = by(F(1, 4), times(r, plus(by(3, r), root(plus(by(9, square(r)), (16, 16))))))
    for key, interval in (
        ("mechanical", energy),
        ("balance", net),
        ("reading", u),
        ("pressure", p),
    ):
        check_duo.enclose(frame[key], interval, key)
    if not frame["balance"][0] <= 0 <= frame["balance"][1]:
        raise ValueError("unbalanced report")


def _case(case, lines, powers, moments, wind, active, modes):
    if hashlib.sha256(b"".join(lines)).hexdigest() != case["digest"]:
        raise ValueError("pulse digest")
    raw = case["coeff"]
    if not isinstance(raw, list) or len(raw) != 7 or len(case["frames"]) != 17:
        raise ValueError("wrong number of coefficients or frames")
    for pair, exact in zip(raw[:5], moments, strict=True):
        check_duo.enclose(pair, exact, "lake moment")
    check_duo.enclose(raw[6], (wind, wind), "incident velocity")
    mass = check_duo.decode(raw[5])
    if (active and mass[0] <= 0) or (not active and mass != ZERO):
        raise ValueError("wrong transverse mass")
    fields = (*moments, mass, (wind, wind))
    coeff = [dyadic(v) for v in fields]
    lower = case["closingLower"]
    if type(lower) is not int or lower <= 0:
        raise ValueError("invalid closing bound")
    coarse = refined = [ZERO] * len(KEYS)
    _frame(case["frames"][0], refined)
    h = powers[0]
    stride = len(lines) // 16
    for i, line in enumerate(lines, 1):
        index, window, end, sharp = json.loads(line)
        if type(index) is not int or index != i:
            raise ValueError("wrong pulse order")
        domain, right, new = map(_state, (window, end, sharp))
        reading = add(
            *(product(coeff[i], domain[j]) for i, j in [(1, 3), (2, 4), (5, 5)])
        )
        if (coeff[6][0] - reading[1]) * check_duo.SCALE < lower * UNIT:
            raise ValueError("closing bound exceeds relative velocity")
        swept = _series(domain, coeff, 3, active)
        start = _series(refined, coeff, 2, active)
        for j, key in enumerate(KEYS):
            slope = swept[j][1]
            lo, hi = add(coarse[j], product((0, h[1]), slope))
            if not domain[j][0] < lo <= hi < domain[j][1]:
                raise ValueError(f"step {i} can leave {key} window")
            lo, hi = add(coarse[j], product(h, slope))
            if not right[j][0] <= lo <= hi <= right[j][1]:
                raise ValueError(f"invalid {key} coarse endpoint {i}")
            # The third coefficient ranges over the entire swept panel.
            left, first, second = start[j]
            terms = first, second, swept[j][3]
            lo, hi = add(
                left, *(product(t, p) for t, p in zip(terms, powers, strict=True))
            )
            if not new[j][0] <= lo <= hi <= new[j][1]:
                raise ValueError(f"invalid {key} refined endpoint {i}")
        coarse, refined = right, new
        if i % stride == 0:
            _frame(case["frames"][i // stride], refined)

    _frame(case["coarseFinal"], coarse)
    for frame in (*case["frames"], case["coarseFinal"]):
        _field(frame, modes, fields)


def verify(data, trace: bytes):
    """Verify both cases for the stated horizon and supplied transverse mass."""
    try:
        n = data["steps"]
        if (
            type(n) is not int
            or n < 16
            or n % 16
            or type(data["bits"]) is not int
            or data["bits"] != 112
            or not isinstance(data["mach"], str)
            or not isinstance(data["time"], str)
            or not isinstance(trace, bytes)
            or not trace.isascii()
        ):
            raise ValueError("invalid pulse header")
        mach, time = F(data["mach"]), F(data["time"])
        lines = trace.splitlines(keepends=True)
        if mach <= 1 or time <= 0 or len(lines) != 2 * n:
            raise ValueError("invalid compression, horizon or trace length")
        wind = 2 * (mach**2 - 1) / (3 * mach)
        moments = check_duo.moments(0)
        powers = [dyadic(((time / n) ** j,) * 2) for j in (1, 2, 3)]
        modes = data["modes"]
        if type(modes) is not int or modes < 0:
            raise ValueError("invalid rendering order")
        _case(data["active"], lines[:n], powers, moments, wind, True, modes)
        _case(data["control"], lines[n:], powers, moments, wind, False, modes)
    except (KeyError, IndexError, TypeError, ArithmeticError) as exc:
        raise ValueError("malformed mixed pulse record") from exc


def main():
    """Check the assembled run against the pinned external mass quadrature."""
    import sys
    from pathlib import Path

    from solvers.ribbon import tail_mass

    base = Path(sys.argv[1])
    data = json.loads((base / "mixed.json").read_bytes())
    mass = tail_mass()
    if data["active"]["coeff"][5] != [mass.lo, mass.hi]:
        raise ValueError("transverse mass mismatch")
    verify(data, (base / "panels.jsonl").read_bytes())


if __name__ == "__main__":
    main()
