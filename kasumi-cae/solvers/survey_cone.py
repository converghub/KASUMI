"""Joint feasibility of the reduced measurements, independently of the decoder.

Coordinates are H, D, u=2S-7F, v=7F-S, L. H,D,v,L must be positive and
u may vanish at the viscosity horizon. F=(u+2v)/7 and S=u+v. Stops
do not depend on H,L, so omit both. Compatibility in these coordinates
does not prove a full field solution for the measurements.
"""

from fractions import Fraction as Q

from .impact_core import ONE, ZERO
from .impact_interval import I
from .survey_grid import cut, factors, probes, replays
from .survey_linear import dot, feasible, permits

# Moments of the three shaped windows. ImpactLensExactFinite.
MOMENTS = (
    (Q(27, 40), Q(423, 1000), Q(16677, 35000)),
    (Q(11, 40), Q(2179, 5000), Q(17527, 35000)),
    (Q(19, 40), Q(2147, 2500), Q(0)),
)


def thermal_row(a, b, c, slip):
    d, f, s = (I(1 + 3 * x) for x in (a, b, c))
    return (ONE, d, f / 7 + s, 2 * f / 7 + s, I(1 + 3 * slip))


def numerical_row(T, d, g=None):
    rate = (g or factors(T, d))["net"] if d.j else -cut(I(T / d.n))
    return (
        rate,
        I(Q(-1, 14 * d.m**2)),
        I(Q(1 - 3 * d.n, 28 * d.n * d.m**2)),
    )


def observation_rows(T, d, mode, g=None):
    if mode == "stops":
        return tuple(numerical_row(T, x, g) for x in probes(d))
    two = (thermal_row(0, 0, 0, 0), thermal_row(1, 1, 1, 1))
    if mode == "mixed":
        return two + tuple((ZERO, *numerical_row(T, x), ZERO) for x in replays(T))
    if mode == "thermal":
        return two + tuple(thermal_row(*row, 0) for row in MOMENTS)
    raise ValueError("未知の測定方式です。")


def inequalities(rows, samples, inner):
    """The outer polyhedron contains every compatible point.

    In the inner one, each signal lies within its measured range for
    every choice of coefficients in the supplied intervals.
    """
    A, b = [], []
    for row, sample in zip(rows, samples, strict=True):
        lo, hi = tuple(x.lo for x in row), tuple(x.hi for x in row)
        if inner:
            lo, hi = hi, lo
        A.extend((lo, tuple(-x for x in hi)))
        b.extend((sample.value + sample.error, sample.error - sample.value))
    return A, b


def separation(rows, samples, strict, w):
    """Recheck a single signed combination against the original channels."""
    costs = [
        sum((min(c * m.lo, c * m.hi) for c, m in zip(w, column, strict=True)), Q(0))
        for column in zip(*rows, strict=True)
    ]
    cap = sum(
        (c * a.value + abs(c) * a.error for c, a in zip(w, samples, strict=True)),
        Q(0),
    )
    return min(costs) >= 0 and cap <= 0 and cap < dot(costs, strict)


def check(T, d, mode, samples, g=None):
    rows = observation_rows(T, d, mode, g)
    names = ("shock", "drag", "2S-7F", "7F-S", "slip")
    if mode == "stops":
        names = names[1:-1]
    strict = tuple(k != "2S-7F" for k in names)
    A, b = inequalities(rows, samples, False)
    point, weights = feasible(A, b, strict)
    if point is None:
        w = tuple(a - b for a, b in zip(weights[::2], weights[1::2], strict=True))
        if not separation(rows, samples, strict, w):
            raise ArithmeticError("測定値の矛盾を再確認できません。")
        return {"kind": "excluded", "weights": list(map(str, w))}

    inner, _ = inequalities(rows, samples, True)
    if not permits(point, inner, b, strict):
        point, _ = feasible(inner, b, strict)
        if point is None:
            return {"kind": "undetermined"}
    return {
        "kind": "compatible",
        "coordinates": dict(zip(names, map(str, point), strict=True)),
    }
