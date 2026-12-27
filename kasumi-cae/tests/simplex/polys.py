"""Small exact polynomial oracle. Coefficients and evaluations are rational."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import factorial, perm, prod


def powers(d, n):
    return sorted((a for a in product(range(n + 1), repeat=d) if sum(a) <= n), key=sum)


def unit(d, i):
    return tuple(int(i == j) for j in range(d))


def basis(a):
    return {a: F(1)}


def constant(d, t):
    return {(0,) * d: F(t)} if t else {}


def add(*ps):
    acc = {}
    for p in ps:
        for a, v in p.items():
            acc[a] = acc.get(a, 0) + v
    return {a: v for a, v in acc.items() if v}


def scale(s, p):
    return {a: v * s for a, v in p.items()} if s else {}


def sub(p, q):
    return add(p, scale(-1, q))


def mul(p, q):
    terms = {}
    for a, u in p.items():
        for b, v in q.items():
            c = tuple(i + j for i, j in zip(a, b, strict=True))
            terms[c] = terms.get(c, 0) + u * v
    return {a: v for a, v in terms.items() if v}


def value(p, x):
    return sum(
        (v * prod(t**k for t, k in zip(x, a, strict=True)) for a, v in p.items()), F(0)
    )


def deriv(p, i):
    return {a[:i] + (a[i] - 1,) + a[i + 1 :]: a[i] * v for a, v in p.items() if a[i]}


def div(field):
    return add(*(deriv(p, i) for i, p in enumerate(field)))


def integral(p, d, face=None):
    dim = d if face is None else d - 1
    return sum(
        (
            v * F(prod(factorial(k) for k in a), factorial(dim + sum(a)))
            for a, v in p.items()
            if not face or a[face - 1] == 0
        ),
        F(0),
    )


def normal(field, f):
    return add(*field) if f == 0 else scale(-1, field[f - 1])


def inverse(A):
    n = len(A)
    A = [[F(v) for v in row] + list(unit(n, i)) for i, row in enumerate(A)]
    for i in range(n):
        pivot = next(k for k in range(i, n) if A[k][i])
        A[pivot], A[i] = A[i], A[pivot]
        A[i] = [F(v) / A[i][i] for v in A[i]]
        for k in range(n):
            if k != i and A[k][i]:
                a = A[k][i]
                A[k] = [x - a * y for x, y in zip(A[k], A[i], strict=True)]
    assert all(row[:n] == list(unit(n, i)) for i, row in enumerate(A))
    return [row[n:] for row in A]


def lattice(d, n):
    return [tuple(F(k, n) for k in a) for a in powers(d, n)]


def nodes(d):
    corners = [unit(d, i) for i in range(-1, d)]
    return corners + [
        tuple(F(u + v, 2) for u, v in zip(a, b, strict=True))
        for a, b in combinations(corners, 2)
    ]


@lru_cache(maxsize=2)
def shape(d):
    # Interpolate the canonical basis of nodal values in the monomial basis.
    order = powers(d, 2)
    V = [[value(basis(a), x) for a in order] for x in nodes(d)]
    M = inverse(V)
    return [
        {a: v for a, v in zip(order, column, strict=True) if v}
        for column in zip(*M, strict=True)
    ]


def field(values):
    d = len(values[0])
    return [
        add(*(scale(F(row[j]), p) for row, p in zip(values, shape(d), strict=True)))
        for j in range(d)
    ]


def det(A):
    if len(A) == 1:
        return A[0][0]
    return add(
        *(
            scale((-1) ** j, mul(u, det([r[:j] + r[j + 1 :] for r in A[1:]])))
            for j, u in enumerate(A[0])
        )
    )


def geometry(points):
    d = len(points[0])
    J = [[deriv(p, i) for i in range(d)] for p in field(points)]
    D = det(J)
    adj = [
        [
            scale(
                (-1) ** (i + j), det([r[:i] + r[i + 1 :] for r in J[:j] + J[j + 1 :]])
            )
            for j in range(d)
        ]
        for i in range(d)
    ]
    return J, D, adj


def apply(A, vec):
    return [add(*(mul(v, u) for v, u in zip(row, vec, strict=True))) for row in A]


def bernstein(p, d, n):
    # Homogenize the monomial expansion by multiplying by (sum lambda)^(n-|a|).
    def coeff(seq):
        count = tuple(seq.count(i + 1) for i in range(d))
        return sum(
            (
                v
                * F(
                    prod(perm(j, k) for j, k in zip(count, a, strict=True)),
                    perm(n, sum(a)),
                )
                for a, v in p.items()
            ),
            F(0),
        )

    from itertools import combinations_with_replacement

    return {s: coeff(s) for s in combinations_with_replacement(range(d + 1), n)}


def bubble(p, d):
    x = [basis(unit(d, i)) for i in range(d)]
    dz = [deriv(p, i) for i in range(d)]
    euler = add(*(mul(t, z) for t, z in zip(x, dz, strict=True)))
    return [mul(t, sub(z, euler)) for t, z in zip(x, dz, strict=True)]


@lru_cache(maxsize=2)
def modes(d):
    # Differentiate H grad directly, without the triangular operator formula.
    order = powers(d, d)
    mesh = lattice(d, d)
    C = [basis(a) for a in order]
    L = [sub(constant(d, value(p, (0,) * d)), div(bubble(p, d))) for p in C]
    inv = inverse([[value(row, x) for row in L] for x in mesh])
    potential = [
        {a: v for a, v in zip(order, col, strict=True) if v}
        for col in zip(*inv, strict=True)
    ]
    lifted = [bubble(p, d) for p in potential]
    for k, (p, w) in enumerate(zip(potential, lifted, strict=True)):
        assert all(
            value(div(w), x) == value(p, (0,) * d) - int(k == i)
            for i, x in enumerate(mesh)
        )
        assert not integral(div(w), d)
        for f in range(d + 1):
            assert all(
                not value(normal(w, f), x)
                for x in lattice(d, d + 1)
                if (1 - sum(x), *x)[f] == 0
            )
    return potential, lifted


def combine(terms, coeff):
    return [
        add(*(scale(a, p) for a, p in zip(coeff, row, strict=True)))
        for row in zip(*terms, strict=True)
    ]


def rt(delta):
    d = len(delta) - 1
    return [
        scale(
            factorial(d - 1),
            sub(scale(sum(delta), basis(unit(d, i))), constant(d, delta[i + 1])),
        )
        for i in range(d)
    ]


def solve_pull(points, velocity, target):
    d = len(points[0])
    J, D, A = geometry(points)
    sign = 1 if value(D, (0,) * d) > 0 else -1
    D = scale(sign, D)
    raw = [scale(sign, p) for p in apply(A, field(velocity))]
    rates = [integral(normal(raw, f), d, f) for f in range(d + 1)]
    samples = [value(div(raw), x) for x in lattice(d, d)]
    interior = combine(modes(d)[1], samples)
    exterior = rt([t - r for t, r in zip(target, rates, strict=True)])
    updated = [add(u, v, w) for u, v, w in zip(raw, interior, exterior, strict=True)]
    assert div(updated) == constant(d, factorial(d) * sum(target))
    assert [integral(normal(updated, f), d, f) for f in range(d + 1)] == target
    return J, D, raw, rates, samples, interior, updated


def rational_advection(v, d):
    def advect(p):
        return add(*(mul(w, deriv(p, i)) for i, w in enumerate(v)))

    adv = [advect(p) for p in shape(d)]
    return [[integral(mul(p, r), d) for r in adv] for p in shape(d)]
