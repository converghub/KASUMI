"""Rational tests of the interface formulas on constant-transverse modes."""
from collections import Counter
from fractions import Fraction as Q
import random

from variants import METHODS, SHIFTS


def test(ok, *args):
    if not ok:
        raise ValueError(args)


def axpy(a, x, y):
    test(len(x) == len(y))
    return [a*u+v for u, v in zip(x, y)]


def diff(x, y):
    return axpy(-1, y, x)


def dot(x, y):
    test(len(x) == len(y))
    return sum(i*j for i, j in zip(x, y))


def pin_solve(tau, rhs):
    """Eliminate only the constant-transverse path with unit edge weights."""
    n = len(rhs)
    diag = [t + 2 for t in tau]
    diag[0] -= 1
    diag[-1] -= 1
    x = list(rhs)
    for i in range(1, n):
        diag[i] -= 1 / diag[i-1]
        x[i] += x[i-1] / diag[i-1]
    x[-1] = x[-1] / diag[-1] if diag[-1] else Q(0)
    for i in reversed(range(n-1)):
        x[i] = (x[i]+x[i+1])/diag[i]
    return [v-x[0] for v in x]


def system(rho, storage, tau, rng, counts):
    n = len(rho)
    z = tau if any(tau) else [Q(0)]*(n-1)+[Q(1)]
    # In a plane the four transverse neighbours have the same value.
    u = [(6+t)/(6+s*r) for s, r, t in zip(storage, rho, tau)]
    C = [r*x for r, x in zip(rho, u)]
    test(u[0] == u[-1] == 1)
    eta = [c*s for c, s in zip(C, storage)]
    columns = []
    for i in range(n-1):
        if rho[i] == rho[i+1]:
            continue
        incidence = [0]*n
        incidence[i], incidence[i+1] = -1, 1
        factor = (rho[i+1]-rho[i])/(rho[i+1]+rho[i])
        row = [0]*n
        row[i], row[i+1] = factor*u[i], factor*u[i+1]
        columns.append((incidence, row))
    for i in range(1, n-1):
        if u[i] == 1:
            continue
        incidence = [0]*n
        incidence[i-1:i+2] = [1, 4, 1]
        row = [0]*n
        row[i] = 1-u[i]
        columns.append((incidence, row))

    def D(y):
        test(len(y) == len(columns))
        v = [Q(0)]*n
        for value, (incidence, _) in zip(y, columns):
            v = axpy(value, incidence, v)
        return v

    def T(v):
        return [dot(row, v) for _, row in columns]

    def S(v):
        out = [s*x for s, x in zip(storage, v)]
        for i in range(n-1):
            f = 2*(v[i+1]-v[i])/(rho[i]+rho[i+1])
            out[i] -= f
            out[i+1] += f
        return out

    def H(v):
        return pin_solve(tau, v)

    def project(v):
        return axpy(-sum(v)/sum(z), z, v)

    def random_vec(m):
        return [Q(rng.randrange(-99, 100), rng.randrange(1, 20)) for _ in range(m)]

    b = random_vec(n)
    y = random_vec(len(columns))
    e = [Q(1)]*n
    w = [1/c for c in C]
    direction = T(w)
    h = H(storage)
    alpha, base = sum(eta), sum(storage)
    d = base-dot(eta, h)
    if not base:
        b[0] -= sum(b)
        q = H(diff(b, D(y)))
        state = [c*x for c, x in zip(C, q)]
        test(diff(S(state), b) == project(D(diff(T(q), y))), "zero storage")
        counts["zero"] += 1
        return
    counts["positive" if d > 0 else "negative" if d < 0 else "pole"] += 1
    if not any(tau):
        counts["singular_reference"] += 1
    k = w[0]
    U = H(D(direction))
    test(U == axpy(k, e, diff(h, w)) and dot(eta, U) == alpha*k-d, "rank-one direction")

    def reduced(x, shift):
        v = H(D(x))
        if shift is None:
            q = axpy(-dot(eta, v)/alpha, e, v)
        else:
            q = axpy(dot(eta, v)/(d+shift*alpha), axpy(-shift, e, h), v)
        return axpy(1, T(q), x)

    rhs = H(diff(b, D(y)))
    target = T(axpy(d/alpha, e, h))
    test(reduced(direction, None) == target, "coarse response")
    for variant in METHODS:
        if variant == "scaled" or (variant == "legacy" and not d):
            continue
        beta = Q(0)
        if variant in SHIFTS:
            peak, gamma = SHIFTS[variant]
            beta = max(Q(0), max(h) if peak else (Q(gamma)*base-d)/alpha)
            test(d+beta*alpha >= Q(gamma)*base, "denominator")
        den = d+beta*alpha
        c = (sum(b)-dot(eta, rhs))/den
        q = axpy(-c, axpy(-beta, e, h), rhs)
        p = [v*t+c for v, t in zip(q, C)]
        residual = diff(T(q), y)
        test(diff(S(p), b) == project(D(residual)), "physical equation")
        test(q[0] == beta*c, "pin")
        for c0 in (Q(0), sum(b)/base):
            transformed = axpy(c-c0, direction, y)
            load = axpy(-c0, storage, b)
            v = H(diff(load, D(transformed)))
            r = axpy((sum(load)-dot(eta, v))/alpha, e, v)
            test(r == axpy(c-c0, w, q), "cell state")
            test(diff(T(r), transformed) == residual, "interface residual")
            test(c == (r[0]+k*c0)/(beta+k), "inverse correspondence")
        g = dot(eta, H(D(y)))
        test(reduced(y, beta) == axpy(g/den, target, reduced(y, None)), "rank-one product")
        theta = den/(alpha*(beta+k))
        test(reduced([theta*t for t in direction], beta) == target, "coarse direction")
        adjusted = axpy(-g/(alpha*(beta+k)), direction, y)
        test(reduced(adjusted, beta) == reduced(y, None), "inverse rank-one map")
        counts["comparisons"] += 1


def main():
    rng = random.Random(81427)
    counts = Counter()
    for a, r, t in [(Q(3, 4), 1, 12), (Q(3, 2), 16, 9)]:
        for dt in (Q(-1, 2**49), 0, Q(1, 2**49)):
            system([Q(1), Q(r), Q(1)], [a, Q(t)+dt, a], [a]*3, rng, counts)
    for n in range(3, 11):
        for seed in range(12):
            ratio = Q(rng.choice([1, 2, 64, 1000]))
            mass = Q(0) if seed % 3 == 0 else Q(rng.choice([1, 3, 9]), 2**(seed % 5))
            rho = [Q(1), *(Q(rng.choice([1, 16, ratio])) for _ in range(n-2)), ratio]
            storage = [mass, *(Q(rng.randrange(0, 128), 1 << rng.randrange(4))
                              for _ in range(n-2)), mass]
            if not seed:
                storage = [Q(0)]*n
            tau = [mass*(1 if i < n//2 else ratio) for i in range(n)]
            system(rho, storage, tau, rng, counts)
    test(counts["pole"] >= 2 and min(counts[k] for k in ("positive", "negative", "zero",
                                                        "singular_reference")) > 0)
    print(dict(counts))


if __name__ == "__main__":
    main()
