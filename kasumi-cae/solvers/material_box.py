"""A 9-mode 3D material calculation with exact dyadic Hermite data.

The state is (F, V, four losses, shock, reversible work, supply).
The translation from the Lean position variable Q to F = I + Q preserves
distances. One trial curve is computed independently of its enclosure.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import lcm

from flint import arb, ctx

from .material_domain import cube_cells, domain

SCALE = 1 << 48
TICKS = 10**12
HEATS = ("drag", "fluid", "solid", "slip", "shock")
# Negative e00 drives compression. Four unit Dirac ports observe entries of V.
PORTS = (0, 1, 4, 8)
INITIAL = (
    1,
    0,
    0,
    0,
    1,
    0,
    0,
    0,
    1,
    -0.5,
    -0.5,
    0.25,
    0.5,
    -0.25,
    -0.125,
    -0.125,
    0.125,
    -0.25,
) + (0,) * 7
RADIUS = Fraction(1, 1024)


def cofactor(a):
    return tuple(
        a[3 * k + r] * a[3 * l + s] - a[3 * k + s] * a[3 * l + r]
        for (k, l) in ((1, 2), (2, 0), (0, 1))
        for (r, s) in ((1, 2), (2, 0), (0, 1))
    )


def det(a):
    x, y, z, u, v, w, p, q, r = a
    return x * (v * r - w * q) + y * (w * p - u * r) + z * (u * q - v * p)


def corner_bounds(lower, upper, padding=0):
    """Exact extrema on an independent 3 by 3 entry box (row major)."""
    if len(lower) != 9 or len(upper) != 9:
        raise ValueError("expected two 3 by 3 matrices")

    def rational(x):
        if type(x) not in (Fraction, int):
            raise TypeError("use exact Fraction or integer endpoints")
        return Fraction(x)

    pad = rational(padding)
    if pad < 0:
        raise ValueError("negative padding")
    pairs = []
    for a, b in zip(lower, upper, strict=True):
        if rational(a) > rational(b):
            raise ValueError("unordered interval")
        pairs.append((a - pad, b + pad))
    scale = lcm(*(x.denominator for pair in pairs for x in pair))
    ints = [(int(a * scale), int(b * scale)) for a, b in pairs]
    values = [det(a) for a in product(*ints)]
    return Fraction(min(values), scale**3), Fraction(max(values), scale**3)


def ball(x):
    return arb(x.numerator) / x.denominator if isinstance(x, Fraction) else arb(x)


class Jet:
    """Value, first and second derivatives along a scalar parameter."""

    __slots__ = ("d", "dd", "x")

    def __init__(self, x, d, dd=0):
        self.x, self.d, self.dd = x, d, dd

    def __neg__(self):
        return Jet(-self.x, -self.d, -self.dd)

    def __add__(self, b):
        if not isinstance(b, Jet):
            return Jet(self.x + b, self.d, self.dd)
        return Jet(self.x + b.x, self.d + b.d, self.dd + b.dd)

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        if not isinstance(b, Jet):
            return Jet(self.x * b, self.d * b, self.dd * b)
        return Jet(
            self.x * b.x,
            self.d * b.x + self.x * b.d,
            self.dd * b.x + 2 * self.d * b.d + self.x * b.dd,
        )

    __rmul__ = __mul__

    def __truediv__(self, b):
        if not isinstance(b, Jet):
            return Jet(self.x / b, self.d / b, self.dd / b)
        x = self.x / b.x
        d = (self.d - x * b.d) / b.x
        return Jet(x, d, (self.dd - x * b.dd - 2 * d * b.d) / b.x)

    def __rtruediv__(self, b):
        return Jet(arb(b), arb(0)) / self

    def __pow__(self, n):
        if n < 2:
            raise ValueError("expected a power of at least two")
        return Jet(
            self.x**n,
            n * self.x ** (n - 1) * self.d,
            n * self.x ** (n - 1) * self.dd
            + n * (n - 1) * self.x ** (n - 2) * self.d**2,
        )


def root(a, n):
    if not isinstance(a, Jet):
        return a.root(n)
    y = a.x.root(n)
    m = n * y ** (n - 1)
    d = a.d / m
    return Jet(y, d, (a.dd - n * (n - 1) * y ** (n - 2) * d**2) / m)


def positive(x, slopes):
    if not isinstance(x, Jet):
        return x.max(arb(0))
    if slopes:
        # A positive-part secant lies in [0,1]. Only d is used on the tube.
        return Jet(x.x.max(arb(0)), x.d * arb("0.5", "0.5"))
    # On each trial slab the Bernstein coefficients certify the active side.
    return x


@lru_cache(maxsize=1)
def default_domain():
    return domain(cube_cells())


def acceleration(loads, body):
    # Right multiplication by (integral of rho X X^T)^-1.
    inverse = tuple(map(ball, body.inverse))
    return tuple(
        sum(loads[i + k] * inverse[3 * k + j] for k in range(3))
        for i in (0, 3, 6)
        for j in range(3)
    )


def guard_stress(j, body):
    return ball(sum(body.volumes)) * (j - 1) ** 3 * (j + 3) / j**4


def field(y, wind, strength, body, *, slopes=False, detached=False):
    """Medium.field with the optional recoverable compression stress."""
    f, v, z = y[:9], y[9:18], y[18:]
    j = det(f)
    a = root(j, 3)
    norm = sum(x * x for x in f)
    cof = cofactor(f)
    # Reference pressure 1/8, rigidity 1.
    mu = ball(body.volumes[2])
    iso = ball(sum(body.volumes)) / 8 * (1 - 1 / j**2) - mu * 2 * norm / (3 * a)
    shear = mu * 2 * (2 * norm / 3 - a**2)
    extra = guard_stress(j, body)
    loads = [
        -(shear * x + (iso + strength * extra) * c) for x, c in zip(f, cof, strict=True)
    ]
    rates = apply_ports(loads, v, z, wind, PORTS, slopes=slopes, detached=detached)
    return (*v, *acceleration(loads, body), *rates)


def apply_ports(loads, v, z, wind, ports, *, slopes=False, detached=False):
    """Add four loss forces and inlet traction in place, return the book rates."""
    gain = 1 + positive(sum(z[:5]), slopes) / 8
    loss = []
    for i in ports:
        loads[i] -= gain * v[i]
        loss.append(gain * v[i] ** 2)
    closing = Jet(arb(0), arb(0)) if detached else positive(wind + v[0], slopes)
    mach = (3 * closing + root(9 * closing**2 + 16, 2)) / 4
    push = mach * closing
    loads[0] -= push
    shock = push * closing * (mach**2 - 1) / (2 * (mach**2 + 2))
    rev = mach * (3 * mach**2 / (mach**2 + 2) - 1) / 2
    supply = -push * v[0] + closing * (1 + push) / 2
    return (*loss, shock, rev, supply)


def rounded(y):
    return [int((x.mid() * SCALE + arb("0.5")).floor().unique_fmpz()) for x in y]


def decode(row):
    if len(row) != 25 or any(type(x) is not int for x in row):
        raise ValueError("expected 25 integer coordinates")
    return tuple(arb(x) / SCALE for x in row)


def solve(steps, strength, wind=Fraction(3, 2), *, cells=None, end=Fraction(1, 8)):
    """Return the knots and endpoint slopes, as integers divided by 2^48."""
    if type(steps) is not int or steps <= 0:
        raise ValueError("positive step count required")
    if type(end) not in (int, Fraction) or end <= 0:
        raise ValueError("positive rational duration required")
    body = default_domain() if cells is None else domain(cells)
    with ctx.workprec(144):
        h = ball(end) / steps
        w, r = ball(wind), ball(strength)

        def rhs(y):
            return field(y, w, r, body)

        def shifted(y, k, s):
            return tuple(x + s * d for x, d in zip(y, k, strict=True))

        y = tuple(map(arb, INITIAL))
        knots = []
        for i in range(steps + 1):
            k = rhs(y)
            knots.append([rounded(y), rounded(k)])
            if i == steps:
                break
            b = rhs(shifted(y, k, h / 2))
            c = rhs(shifted(y, b, h / 2))
            d = rhs(shifted(y, c, h))
            slope = tuple(
                (l + 2 * m + 2 * n + o) / 6
                for l, m, n, o in zip(k, b, c, d, strict=True)
            )
            y = decode(rounded(shifted(y, slope, h)))
        return knots
