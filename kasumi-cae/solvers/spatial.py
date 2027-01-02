"""Galerkin trial for a countable shear profile and axial compression.

The basis is e0 for axial displacement X and ei for transverse X^i/i!,
i >= 1. The mass test includes unit Hilbert inertia. The cube [-1,1]^3
has density 1 above Y=0, 2 below and 3 in the central unit cube.
All solid response is integrated by monomial moments, with no quadrature.
"""

from fractions import Fraction
from functools import lru_cache
from math import factorial

from flint import arb, ctx, fmpq, fmpq_mat

from .material_box import SCALE, apply_ports, ball, root, rounded

PORTS = range(4)


def parameters(degree, steps, mach, end):
    if type(degree) is not int or degree < 3:
        raise ValueError("degree must include all four loss ports")
    if type(steps) is not int or steps < 1:
        raise ValueError("expected a positive integer step count")
    if type(mach) not in (int, Fraction) or mach < 1:
        raise ValueError("the inlet shock Mach number must be rational and at least 1")
    if type(end) not in (int, Fraction) or end <= 0:
        raise ValueError("expected a positive rational duration")
    # Initial v0 = -1/2. Invert the shock law at the initial closing speed.
    wind = Fraction(1, 2) + Fraction(2, 3) * (mach - Fraction(1, mach))
    return wind


def initial(p):
    return (
        [0] * (p + 1)
        + [-SCALE // 2, SCALE // 2, -SCALE // 4, SCALE // 8]
        + [0] * (p - 3 + 7)
    )


def solid(n):
    return fmpq(0) if n % 2 else fmpq(1, (n + 1) * 2**n)


def moment(n):
    # Cross section has line density 6 + (3/2) 1_{|X|<=1/2}.
    return fmpq(0) if n % 2 else fmpq(12, n + 1) + fmpq(3, 2) * solid(n)


@lru_cache(maxsize=8)
def matrices(p):
    def entry(i, j):
        if i == 0 or j == 0:
            return 1 + moment(2) if i == j else fmpq(0)
        return int(i == j) + moment(i + j) / (factorial(i) * factorial(j))

    indices = range(p + 1)
    m = fmpq_mat([[entry(i, j) for j in indices] for i in indices])
    return tuple(tuple(map(tuple, a.tolist())) for a in (m, m.inv()))


def transform(matrix, v):
    return tuple(
        sum(y * arb(x) for x, y in zip(row, v, strict=True) if x) for row in matrix
    )


def multiply(a, b):
    poly = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            poly[i + j] += x * y
    return poly


def integral(poly, shift=0):
    return sum(poly[i] * arb(solid(i + shift)) for i in range(shift % 2, len(poly), 2))


def forces(q):
    """Minus the gradient of pressure plus quartic isochoric energy."""
    a = 1 + q[0]
    r = root(a, 3)
    sigma = [x / factorial(i) for i, x in enumerate(q[1:])]
    norm = multiply(sigma, sigma)
    norm[0] += a**2 + 2
    # I = F:F. Solid potential density I (I/3 - a^(2/3)).
    tau = [4 * x / 3 for x in norm]
    tau[0] -= 2 * r**2
    shear = multiply(tau, sigma)
    pressure = 1 - 1 / a**2  # volume 8 times reference pressure 1/8
    axial = -pressure - a * integral(tau) + 2 * integral(norm) / (3 * r)
    return [axial, *(-integral(shear, i) / factorial(i) for i in range(len(sigma)))]


def loads(y, wind, p):
    q, v = y[: p + 1], y[p + 1 : -7]
    f = forces(q)
    rates = apply_ports(f, v, y[-7:], wind, PORTS)
    return (*v, *f, *rates)


def weighted_derivative(d, p):
    return (*d[: p + 1], *transform(matrices(p)[0], d[p + 1 : -7]), *d[-7:])


def decode(row, p):
    if len(row) != 2 * (p + 1) + 7 or any(type(x) is not int for x in row):
        raise ValueError("invalid dyadic spatial record")
    return tuple(arb(x) / SCALE for x in row)


def solve(degree, steps, mach, end):
    """Produce a dyadic C1 curve. Only the independent residual pass accepts it."""
    wind = parameters(degree, steps, mach, end)
    p = degree
    inverse = matrices(p)[1]
    with ctx.workprec(160):
        h = ball(end) / steps

        def rhs(y):
            f = loads(y, ball(wind), p)
            return (*f[: p + 1], *transform(inverse, f[p + 1 : -7]), *f[-7:])

        def shift(y, slope, delta):
            return tuple(x + delta * d for x, d in zip(y, slope, strict=True))

        knots = []
        y = decode(initial(p), p)
        for i in range(steps + 1):
            k = rhs(y)
            knots.append([rounded(y), rounded(k)])
            if i == steps:
                break
            b = rhs(shift(y, k, h / 2))
            c = rhs(shift(y, b, h / 2))
            d = rhs(shift(y, c, h))
            slope = (
                (l + 2 * m + 2 * n + o) / 6
                for l, m, n, o in zip(k, b, c, d, strict=True)
            )
            y = decode(rounded(shift(y, slope, h)), p)
        return knots
