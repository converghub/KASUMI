"""Continuous-time enclosure for the cubic from material_box.solve.

This is a numerical application of Medium.Global.certified_box. The
translation of the affine model and this interval program are external
to the Lean kernel. All rounding used to accept a trial is outward.
"""

from fractions import Fraction
from itertools import combinations, pairwise

from flint import arb, ctx

from .material_box import (
    INITIAL,
    RADIUS,
    SCALE,
    TICKS,
    Jet,
    acceleration,
    ball,
    cofactor,
    corner_bounds,
    decode,
    default_domain,
    det,
    field,
    guard_stress,
)
from .material_domain import domain


def ticks(x, up=True):
    if not x.is_finite():
        raise ValueError("non-finite enclosure")
    a = x * TICKS
    return int((a.upper().ceil() if up else a.lower().floor()).unique_fmpz())


def block_norm(v):
    # The product norm uses Euclidean matrix blocks and a sup norm book.
    def norm(m):
        return sum(x.abs_upper() ** 2 for x in m).sqrt()

    return max(
        [
            ticks(norm(v[:9])),
            ticks(norm(v[9:18])),
            *(ticks(x.abs_upper()) for x in v[18:]),
        ]
    )


def control_box(a, b, steps, end=Fraction(1, 8)):
    """Cubic Bernstein hull in exact rational arithmetic."""
    n = 3 * steps * end.denominator
    m = end.numerator

    def limits(y, d, z, e):
        vals = (n * y, n * y + m * d, n * z - m * e, n * z)
        return Fraction(min(vals), n * SCALE), Fraction(max(vals), n * SCALE)

    intervals = [limits(*row) for row in zip(*a, *b, strict=True)]
    return tuple(zip(*intervals, strict=True))


def hull(lo, hi, delta=0):
    return [ball(l - delta).union(ball(u + delta)) for l, u in zip(lo, hi, strict=True)]


def residual(a, b, steps, wind, strength, body, end, branch):
    if branch is None:
        # A change of active set can break the second derivative estimate.
        # Cover the full unit interval with 128 exact binary subintervals.
        return max(
            _slab(
                a, b, steps, wind, strength, body, end, branch, arb(2 * i + 1, 1) / 256
            )
            for i in range(128)
        )
    return _slab(a, b, steps, wind, strength, body, end, branch, arb("0.5", "0.5"))


def cubic_jets(y0, d0, y1, d1, k, h, u):
    """Enclose values and the first three time derivatives of a Hermite piece."""
    jets = []
    third = []
    for y, d, z, e in zip(y0, d0, y1, d1, strict=True):
        c2 = 3 * (z - y) - h * (2 * d + e)
        c3 = 2 * (y - z) + h * (d + e)
        jets.append(
            Jet(
                y + u * (h * d + u * (c2 + u * c3)),
                d + k * u * (2 * c2 + u * 3 * c3),
                k * k * (2 * c2 + u * 6 * c3),
            )
        )
        third.append(6 * k**3 * c3)
    return jets, third


def _slab(a, b, steps, wind, strength, body, end, branch, u):
    """Linear interpolation error of the residual on one full slab."""
    k = ball(Fraction(steps) / end)
    h = arb(1) / k
    y0, d0 = map(decode, a)
    y1, d1 = map(decode, b)
    jets, third = cubic_jets(y0, d0, y1, d1, k, h, u)
    if branch is None:
        # A kink invalidates the second derivative estimate. Bound the full
        # residual directly with no differentiation of the positive part.
        f = field([z.x for z in jets], wind, strength, body)
        return block_norm([z.d - v for z, v in zip(jets, f, strict=True)])
    f = field(jets, wind, strength, body, detached=branch == "detached")
    # |g - I g| <= h^2 sup |g''| / 8 for each residual component.
    edge = []
    for y, d in ((y0, d0), (y1, d1)):
        edge.append(
            [
                (v - x).abs_upper()
                for v, x in zip(d, field(y, wind, strength, body), strict=True)
            ]
        )
    bound = [
        l.max(r) + (m - v.dd).abs_upper() * (h * h / 8)
        for l, r, m, v in zip(*edge, third, f, strict=True)
    ]
    return block_norm(bound)


def tube_lipschitz(lower, upper, radius, body, wind):
    # Each input direction of product norm <= 1 has every entry in [-1,1].
    # The hull is convex, including both branches of both positive parts.
    f = [Jet(x, arb(0, 1)) for x in hull(lower, upper, radius)]
    if not det([x.x for x in f[:9]]) > 0:
        raise ValueError("the convex hull does not certify a positive determinant")
    slopes = [z.d for z in field(f, wind, arb(0), body, slopes=True)]
    return block_norm(slopes), [ticks(x.abs_upper()) for x in slopes[18:23]]


def vorticity_z(lo, hi, radius, low, high):
    """Spatial curl of V F^-1 x, using the padded determinant interval."""
    f = hull(lo[:9], hi[:9], radius)
    c = cofactor(f)
    v = hull(lo[9:18], hi[9:18], radius)
    numerator = sum(v[3 + i] * c[i] - v[i] * c[3 + i] for i in range(3))
    curl = numerator / ball(low).union(ball(high))
    return [ticks(curl, False), ticks(curl)]


def heat_bounds(t, epsilon, slopes, state):
    # The added force has no book component. The heat-rate residual
    # therefore costs epsilon even for a nonzero regularization.
    return [
        min(state, -((-t * (epsilon + Fraction(s * state, TICKS))) // 1))
        for s in slopes
    ]


def unresolved(y, error):
    """Report overlapping or touching intervals. Equal endpoints do not order a pair."""
    return [
        [i, j]
        for i, j in combinations(range(5), 2)
        if abs(y[18 + i] - y[18 + j]) * TICKS <= (error[i] + error[j]) * SCALE
    ]


def certify(
    knots,
    strength,
    wind=Fraction(3, 2),
    *,
    radius=RADIUS,
    cells=None,
    end=Fraction(1, 8),
):
    """Reject missing or inconclusive hypotheses. No exact orbit is read."""
    for x in (strength, wind, radius, end):
        if type(x) not in (int, Fraction):
            raise TypeError("expected exact rational parameters")
    if len(knots) < 2 or strength < 0 or radius <= 0 or end <= 0:
        raise ValueError("invalid curve, strength or radius")
    body = default_domain() if cells is None else domain(cells)
    steps = len(knots) - 1
    with ctx.workprec(144):
        for y, d in knots:
            decode(y)
            decode(d)
        if knots[0][0] != [int(v * SCALE) for v in INITIAL]:
            raise ValueError("wrong initial state")
        w, r = ball(wind), ball(strength)
        slabs = [control_box(a, b, steps, end) for a, b in pairwise(knots)]
        lower, upper = [
            tuple(map(fn, zip(*rows, strict=True)))
            for fn, rows in zip((min, max), zip(*slabs, strict=True), strict=True)
        ]
        eps = m = direct = 0
        bounds = []
        curl = []
        for (a, b), (lo, hi) in zip(pairwise(knots), slabs, strict=True):
            low, high = corner_bounds(lo[:9], hi[:9], body.bound * radius)
            if low <= 0:
                raise ValueError("corner test inconclusive")
            bounds.append([ticks(ball(low), False), ticks(ball(high))])
            curl.append(vorticity_z(lo, hi, radius, low, high))
            f = hull(lo[:9], hi[:9])
            j = det(f)
            if not j > 0:
                raise ValueError("interval determinant inconclusive")
            extra = guard_stress(j, body)
            accel = list(acceleration([extra * c for c in cofactor(f)], body))
            m = max(m, block_norm(accel + [arb(0)] * 16))
            # Bernstein coefficients certify smooth branches on each slab.
            # Only the sum of the five channels enters the positive part.
            n = 3 * steps * end.denominator
            m0 = end.numerator
            y, d, z, e = (sum(row[18:23]) for row in (*a, *b))
            branch = None
            if min(n * y, n * y + m0 * d, n * z - m0 * e, n * z) >= 0:
                if lo[9] + wind >= 0:
                    branch = "active"
                elif hi[9] + wind <= 0:
                    branch = "detached"
            direct += int(branch is None)
            eps = max(eps, residual(a, b, steps, w, r, body, end, branch))
        K, heat_rates = tube_lipschitz(lower, upper, radius, body, w)
        force = Fraction(m, TICKS) * strength
        cost = force + Fraction(eps, TICKS)
        k = arb(K) / TICKS
        error = [
            ticks(ball(cost) * ((k * i * ball(end) / steps).exp() - 1) / k)
            for i in range(steps + 1)
        ]
        if Fraction(error[-1], TICKS) > radius:
            raise ValueError("Gronwall bound exceeds tube radius")
        heats = [
            heat_bounds(Fraction(end) * i / steps, eps, heat_rates, err)
            for i, err in enumerate(error)
        ]
        return {
            "heat_rates": heat_rates,
            "heat_error": heats,
            "common_unresolved": [
                unresolved(y, [err] * 5)
                for (y, _), err in zip(knots, error, strict=True)
            ],
            "scale": TICKS,
            "steps": steps,
            "radius": str(radius),
            "r": str(strength),
            "wind": str(wind),
            "end": str(end),
            "direct_slabs": direct,
            "C": str(body.bound),
            "volumes": list(map(str, body.volumes)),
            "inverse": list(map(str, body.inverse)),
            "epsilon": eps,
            "M": m,
            "K": K,
            "correction": ticks(ball(force)),
            "total": ticks(ball(cost)),
            "state_error": error,
            "field_error": [-((-x * body.bound) // 1) for x in error],
            "tube_determinants": bounds,
            "curl_z": curl,
            "unresolved": [
                unresolved(y, err) for (y, _), err in zip(knots, heats, strict=True)
            ],
        }
