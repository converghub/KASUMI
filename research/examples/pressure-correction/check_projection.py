#!/usr/bin/env python3
"""Independent exact checks of the normalized strip equations in Sections 11–12.

No FFT or C++ solver is used. Form the full Cartesian operator over the
rationals, eliminate its exterior, and compare every reconstructed row with
the projected reduced residual. Trials include non-solutions to expose a
missing projection or incorrect scaling.
"""
import csv
from fractions import Fraction as Q
from random import Random
import sys


def require(test, *details):
    if not test:
        raise ValueError(details)


def dot(a, b):
    require(len(a) == len(b))
    return sum((x*y for x, y in zip(a, b) if x and y), Q(0))


def apply(matrix, x):
    return [dot(row, x) for row in matrix]


def sub(x, y, factor=1):
    require(len(x) == len(y))
    return [a-factor*b for a, b in zip(x, y)]


def unit(n, i):
    return [Q(j == i) for j in range(n)]


def inverse(A):
    n = len(A)
    work = [row+unit(n, i) for i, row in enumerate(A)]
    for j in range(n):
        k = next(i for i in range(j, n) if work[i][j])
        work[j], work[k] = work[k], work[j]
        diag = work[j][j]
        work[j] = [v/diag for v in work[j]]
        for i in range(n):
            if i != j and work[i][j]:
                work[i] = sub(work[i], work[j], work[i][j])
    require(all(row[:n] == unit(n, i) for i, row in enumerate(work)), "inverse")
    return [r[n:] for r in work]


def normalized(base, area):
    """H returns an iterate with zero average on the first axial plane."""
    n = len(base)
    z = list(map(sum, base))
    singular = not any(z)
    work = [row.copy() for row in base]
    if singular:
        z = [Q(i >= n-area) for i in range(n)]
        work[0][0] += 1  # pin a pressure after enforcing compatibility
    require(sum(z) > 0)
    inv = inverse(work)

    def project(x):
        return sub(x, z, sum(x)/sum(z))

    def H(x):
        y = apply(inv, project(x) if singular else x)
        mean = sum(y[:area])/area
        return [v-mean for v in y]

    return H, project, singular


def counterexample():
    base = [[Q(2), Q(-1)], [Q(-1), Q(2)]]
    H, project, singular = normalized(base, 1)
    e = unit(2, 0)
    left, right = apply(base, H(e)), project(e)
    require(not singular and left == [Q(1, 3), Q(-2, 3)] and right == [Q(1, 2), Q(-1, 2)])
    require(left != right and project(left) == right, "projected action")


def edges(width, side):
    for x in range(width):
        for y in range(side):
            for z in range(side):
                i = (x*side+y)*side+z
                if x+1 < width:
                    yield i, i+side*side
                yield i, (x*side+(y+1) % side)*side+z
                yield i, (x*side+y)*side+(z+1) % side


def matrix(rho, storage, links):
    n = len(rho)
    A = [[Q(0)]*n for _ in range(n)]
    for i, s in enumerate(storage):
        A[i][i] = s
    for i, j in links:
        w = 2/(rho[i]+rho[j])
        A[i][i] += w
        A[j][j] += w
        A[i][j] -= w
        A[j][i] -= w
    return A


def check(name, sigma, exterior, change):
    side, width, contrast = 4, 4, Q(7)
    area = side**2
    n = width*area
    N = n+2*area
    rng = Random(20261227)
    ones = [Q(1)]*n
    core = list(edges(width, side))
    whole = list(edges(width+2, side))
    reference = [Q(1) if i < n//2 else contrast for i in range(n)]
    rho = reference.copy()
    storage = [sigma]*n
    for i in range(area, n-area):
        rho[i] = Q((1, 2, 7)[(i+i//side) % 3])
        if change and i % 3 == 0:
            storage[i] += Q(1+i % 7, 13)
    tau = [sigma*r for r in reference]
    U = [(6+t)/(6+s*r) for t, s, r in zip(tau, storage, rho)]
    weights = [r*u for r, u in zip(rho, U)]

    # Two one-plane exteriors with different densities. Build A and b = B u.
    complete = matrix([Q(4, 3)]*area + rho + [Q(9)]*area,
                      [exterior]*area + storage + [2*exterior]*area, whole)
    b = [Q(0)]*N
    for i, j in whole:
        u = Q(rng.randrange(-13, 14), rng.randrange(1, 9))
        b[i] -= u
        b[j] += u
    I = list(range(area, area+n))
    E = list(range(area))+list(range(n+area, N))

    def block(R, C):
        return [[complete[i][j] for j in C] for i in R]

    inv = inverse(block(E, E))
    coupling = block(I, E)
    transpose = block(E, I)
    ext_load = [b[i] for i in E]
    g = sub([b[i] for i in I], apply(coupling, apply(inv, ext_load)))
    P = block(I, I)
    for i, c in enumerate(coupling):
        P[i] = sub(P[i], apply(coupling, apply(inv, c)))
    # Boundary response acts only on the two anchored planes.
    internal = matrix(rho, storage, core)
    base = matrix(ones, tau, core)
    for i in range(n):
        edge = sub(P[i], internal[i])
        require(not any(edge) or i < area or i >= n-area)
        base[i] = sub(base[i], edge, -reference[i])
    H, project, singular = normalized(base, area)
    jumps = [(i, j) for i, j in core if rho[i] != rho[j]]
    changed = [i for i in range(n) if U[i] != 1]
    neighbors = [[] for _ in range(n)]
    for i, j in core:
        neighbors[i].append(j)
        neighbors[j].append(i)

    def T(q):
        y = [(rho[j]-rho[i])*(U[i]*q[i]+U[j]*q[j])/(rho[i]+rho[j]) for i, j in jumps]
        return y+[(1-U[i])*q[i] for i in changed]

    def D(y):
        require(len(y) == len(jumps)+len(changed))
        v = [Q(0)]*n
        for a, (i, j) in zip(y, jumps):
            v[i] -= a
            v[j] += a
        for a, i in zip(y[len(jumps):], changed):
            require(len(neighbors[i]) == 6)
            for j in neighbors[i]:
                v[j] += a
        return v

    # Verify both linear identities on the whole 64-dimensional basis.
    mismatch = 0
    for i in range(n):
        e = unit(n, i)
        lhs = apply(P, [w*j for w, j in zip(weights, e)])
        require(sub(lhs, apply(base, e)) == D(T(e)), name, "column", i)
        v = H(e)
        lhs = apply(base, v)
        require(not sum(v[:area]) and project(lhs) == project(e), name, "projection", i)
        mismatch += lhs != project(e)
    require((mismatch == 0) == singular, name, "projector distinction")

    chi = apply(P, ones)
    eta = [w*c for w, c in zip(weights, chi)]  # P is symmetric
    h = H(chi)
    den = sum(chi)-dot(eta, h)
    if any(chi):
        require(abs(den) > sum(chi)/10**12, name, "scalar denominator")
    else:
        require(not den and not sum(g), name, "unanchored load")
    missing = 0
    for trial in range(7):
        y = [Q(rng.randrange(-5, 6), rng.randrange(1, 6)) if trial else Q(0)
             for _ in range(len(jumps)+len(changed))]
        v = H(sub(g, D(y)))
        c = (sum(g)-dot(eta, v))/den if any(chi) else Q(0)
        q = sub(v, h, c)
        p = [w*a+c for w, a in zip(weights, q)]
        reduced = D(sub(T(q), y))
        defect = sub(apply(P, p), g)
        require(not sum(defect) and defect == project(reduced), name, trial)
        missing += defect != reduced

        # Recover the exterior and check all original equations, including walls.
        exterior_pressure = apply(inv, sub(ext_load, apply(transpose, p)))
        state = exterior_pressure[:area] + p + exterior_pressure[area:]
        residual = sub(apply(complete, state), b)
        require(residual == [Q(0)]*area+defect+[Q(0)]*area, name, "recovery", trial)
    require(not changed or missing > 0, name, "test must expose missing projection")
    return name, N, n, len(jumps), len(changed), int(singular), mismatch, 7, missing


def main():
    counterexample()
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(("model", "cells", "columns", "jump_faces", "changed_products", "singular_base",
                  "failures_without_left_projection", "trial_fields", "failures_without_final_projection"))
    for model in (("zero", Q(0), Q(0), False),
                  ("localized", Q(0), Q(0), True),
                  ("tiny", Q(1, 10**16), Q(0), False),
                  ("variable", Q(1, 8), Q(1, 16), True),
                  ("wings", Q(0), Q(1, 4), False)):
        out.writerow(check(*model))


if __name__ == "__main__":
    main()
