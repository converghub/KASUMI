"""A posteriori bounds against the *untruncated* material system.

External interval implementation of Tail.shear_enclosure, not an elaboration
of a Lean proof term. No reference trajectory or inverse of the infinite
mass matrix enters the check.
"""

from fractions import Fraction
from itertools import pairwise
from math import factorial

from flint import arb, ctx

from .material_box import TICKS, Jet, apply_ports, ball, root
from .material_enclosure import control_box, cubic_jets, heat_bounds, hull, ticks
from .spatial import (
    PORTS,
    decode,
    initial,
    integral,
    loads,
    multiply,
    parameters,
    weighted_derivative,
)

RADIUS = Fraction(1, 64)


def euclidean(v):
    return sum(x.abs_upper() ** 2 for x in v).sqrt()


def residual(y, d, wind, p):
    return [
        (l - r).abs_upper()
        for l, r in zip(weighted_derivative(d, p), loads(y, wind, p), strict=True)
    ]


def abs_shear(q, extent):
    return sum(x.abs_upper() * extent**i / factorial(i) for i, x in enumerate(q[1:]))


def tail(q, acceleration, p):
    """Integral majorants for massSize and stressSize on the trial cubic."""
    a = 1 + q[0]
    if not a > 0:
        raise ValueError("positive trial stretch not certified")
    amplitude = acceleration[0].abs_upper() + sum(
        x.abs_upper() / factorial(i) for i, x in enumerate(acceleration[1:], 1)
    )
    # Cofactor l1 norm <= 1+2a+|sigma|. Pressure acts on the whole body.
    mass = 27 * amplitude / 2
    vol = (1 - 1 / a**2).abs_upper() * (1 + 2 * a + abs_shear(q, arb(1)))
    # Quartic shear acts only on the central unit cube.
    s = abs_shear(q, arb(1) / 2)
    r = root(a, 3)
    norm = a**2 + 2 + arb(0).union(s**2)
    elastic = (4 * norm / 3 - 2 * r**2).abs_upper() * (a + 2 + s)
    elastic += 2 * norm * (1 + 2 * a + s) / (3 * r)
    return 2 * mass / factorial(p + 1) + 2 * (vol + elastic) / factorial(p)


def slab(left, right, steps, end, wind, p, smooth):
    y, d = (decode(row, p) for row in left)
    z, e = (decode(row, p) for row in right)
    h = ball(end) / steps
    jets, third = cubic_jets(y, d, z, e, 1 / h, h, arb("0.5", "0.5"))
    values = [x.x for x in jets]
    rates = [x.d for x in jets]
    spatial = tail(values[: p + 1], rates[p + 1 : -7], p)
    if smooth:
        # Weighted residual D = diag(1,M,1)y' - (v,forces,rates).
        # The maximum deviation of D from its chord is <= h^2 sup|D''|/8.
        terms = [
            u.max(v) + h**2 * (a - b.dd).abs_upper() / 8
            for u, v, a, b in zip(
                residual(y, d, wind, p),
                residual(z, e, wind, p),
                weighted_derivative(third, p),
                loads(jets, wind, p),
                strict=True,
            )
        ]
    else:
        # A positive-part switch can invalidate the chord remainder.
        terms = residual(values, rates, wind, p)
    kin = euclidean(terms[: p + 1])
    test = euclidean(terms[p + 1 : -7])
    book = max(ticks(x) for x in terms[-7:])
    base = max(book, ticks(kin))
    return (
        max(base, ticks(test)),
        ticks(spatial),
        max(base, ticks((test**2 + spatial**2).sqrt())),
    )


def tube(lo, hi, p, wind):
    """Bounds valid in every Hilbert direction, including all higher modes."""
    y = hull(lo, hi)
    delta = ball(RADIUS)
    unit = arb(0, 1)
    a = 1 + y[0] + delta * unit
    if not a > 0:
        raise ValueError("tube reaches zero volume")
    # Eulerian curl_z = (d_X shear velocity) / a on all material labels.
    # On |X|<=1 the norm of the derivative observation is <= 3.
    vx = y[p + 2 : -7]
    sigma_v = vx[0] + unit * sum(
        x.abs_upper() / factorial(i) for i, x in enumerate(vx[1:], 1)
    )
    curl = (sigma_v + 3 * delta * unit) / a
    # The derivative feature norm on |X|<=1/2 is <= sum 2^-j = 2.
    # For a unit displacement perturbation, |da|<=1, |d sigma|<=2.
    s = abs_shear(y[: p + 1], arb(1) / 2) + 2 * delta
    shear = Jet(s * unit, 2 * unit)
    stretch = Jet(a, unit)
    r = root(stretch, 3)
    norm = stretch**2 + 2 + shear * shear
    tau = 4 * norm / 3 - 2 * r**2
    axial = 1 - 1 / stretch**2 + stretch * tau - 2 * norm / (3 * r)
    stress = axial.d.abs_upper() + 2 * (shear * tau).d.abs_upper()
    # Point observations on e0,...,e3 and -e0. Unit-coercive inertia
    # costs at most one when transferring these force variations.
    padded = [Jet(x + delta * unit, unit) for x in y]
    force = [0] * 4
    book = apply_ports(force, padded[p + 1 : -7], padded[-7:], wind, PORTS, slopes=True)
    accel = stress + euclidean([f.d for f in force])
    rates = [ticks(x.d.abs_upper()) for x in book]
    return (
        max(TICKS, ticks(accel), *rates),
        rates[:5],
        ticks(a, False),
        [ticks(curl, False), ticks(curl)],
    )


def invariant(y, p):
    """Signed energy account of the trial, separate from the state estimate."""
    v = y[p + 1 : -7]
    mv = weighted_derivative(y, p)[p + 1 : -7]
    kinetic = sum(x * m for x, m in zip(v, mv, strict=True)) / 2
    a = 1 + y[0]
    slope = [q / factorial(i) for i, q in enumerate(y[1 : p + 1])]
    norm = multiply(slope, slope)
    norm[0] += a**2 + 2
    elastic = integral(multiply(norm, norm)) / 3 - root(a, 3) ** 2 * integral(norm)
    return kinetic + a + 1 / a + elastic + sum(y[-7:-1]) - y[-1]


def observables(knots, p, bound):
    start = decode(knots[0][0], p)
    end = decode(knots[-1][0], p)
    signed = invariant(end, p) - invariant(start, p)
    # At Z=3/4 the interface misses the solid. The second difference of its
    # height at X=0,+/-3/4 has zero contribution at X=0 even in the full law.
    bend = sum(
        2 * end[i] * (arb(3) / 4) ** i / factorial(i) for i in range(2, p + 1, 2)
    )
    return {
        "balance": [ticks(signed, False), ticks(signed)],
        "bend": [ticks(bend, False) - 6 * bound, ticks(bend) + 6 * bound],
    }


def certify(knots, degree, steps, mach, end):
    wind = parameters(degree, steps, mach, end)
    p = degree
    if len(knots) != steps + 1 or any(len(pair) != 2 for pair in knots):
        raise ValueError("incorrect knot count or shape")
    knots = [[list(row) for row in pair] for pair in knots]
    if knots[0][0] != initial(p):
        raise ValueError("incorrect initial condition")
    with ctx.workprec(160):
        for pair in knots:
            for row in pair:
                decode(row, p)
        boxes = [control_box(a, b, steps, end) for a, b in pairwise(knots)]
        lo, hi = (
            [op(col) for col in zip(*(box[i] for box in boxes), strict=True)]
            for i, op in enumerate((min, max))
        )
        w = ball(wind)
        k, rates, lower, curl = tube(lo, hi, p, w)
        errors = []
        switches = 0
        for (a, b), (low, _) in zip(pairwise(knots), boxes, strict=True):
            active = low[p + 1] + wind >= 0 and sum(low[-7:-2]) >= 0
            switches += int(not active)
            errors.append(slab(a, b, steps, end, w, p, active))
        temporal, spatial, epsilon = map(max, zip(*errors, strict=True))
        factor = arb(k) / TICKS
        bound = ticks((arb(epsilon) / k) * (factor * ball(end)).expm1())
        if bound > TICKS * RADIUS:
            raise ValueError("tube too small to close the error bound")
        return {
            "degree": p,
            "steps": steps,
            "mach": str(mach),
            "end": str(end),
            "temporal": temporal,
            "spatial": spatial,
            "epsilon": epsilon,
            "state": bound,
            "labels": 3 * bound,
            "jacobian_lower": lower,
            "curl": curl,
            "lipschitz": k,
            "direct_slabs": switches,
            "heats": knots[-1][0][-7:-2],
            "heat_errors": heat_bounds(end, temporal, rates, bound),
            "knots": knots,
            **observables(knots, p, bound),
        }
