"""Exact dependence of frozen P2 weak reactions on the written face rates.

At fixed P2 velocity, P1 pressure and fixed geometry, only the RT0 lift
varies. In the skew convective form the reference Jacobian cancels. The
coefficient of every free face is rational in the stored nodal velocities.
An internal stationary body is disjoint from every exterior boundary.
"""

from __future__ import annotations

from functools import lru_cache
from itertools import combinations
from math import factorial, prod

import numpy as np


@lru_cache(maxsize=2)
def tensor(d):
    # Each monomial is (signed coefficient, multiset of barycentric indices).
    if d not in (2, 3):
        raise ValueError("Only triangles and tetrahedra are supported")
    indices = range(d + 1)
    basis = [[(2, (j, j)), (-1, (j,))] for j in indices]
    basis.extend([[(4, (i, j))] for i, j in combinations(indices, 2)])
    size = len(basis)
    M = np.zeros((d + 1, size, size), dtype=np.int64)
    denom = 2 * factorial(d + 4)

    def integral(seq):
        return (
            factorial(d + 4)
            // factorial(d + len(seq))
            * prod(factorial(seq.count(k)) for k in indices)
        )

    for face in indices:
        for i, u in enumerate(basis):
            for j, v in enumerate(basis):
                # D_f lambda_k = lambda_k - delta(f,k),
                # D_f = (xi - vertex_f) dot grad_xi.
                for a, r in u:
                    for b, s in v:
                        coeff = integral(r + s) * len(s)
                        for k, t in enumerate(s):
                            if t == face:
                                coeff -= integral(r + s[:k] + s[k + 1 :])
                        M[face, i, j] -= a * b * factorial(d - 1) * coeff
    return M - M.transpose(0, 2, 1), denom


def force_loads(nodes, body, velocity, idx, sign, free, den):
    """Return vectors ell times den, so ell dot delta is the reaction change."""
    d = velocity.shape[1]
    if not len(body):
        return []
    M, divisor = tensor(d)
    if den % divisor:
        raise ValueError("Missing polynomial denominator")
    tests = np.zeros(len(velocity), dtype=np.int64)
    tests[body] = 1
    chi = tests[nodes]
    active = np.flatnonzero(chi.any(axis=1))
    loads = [[0] * len(free) for _ in range(d)]
    # The remainder of the calculation uses unbounded Python integers.
    scale = den // divisor
    values = {}
    for vtx in np.unique(nodes[active]):
        row = []
        for item in velocity[vtx]:
            a, b = float(item).as_integer_ratio()
            if scale % b:
                raise ValueError("Nodal velocity is off the declared lattice")
            row.append(a * (scale // b))
        values[vtx] = row
    coeff = np.einsum("bi,fij->bfj", chi[active], M)
    for local, k in enumerate(active):
        for face, number in enumerate(idx[k]):
            if not free[number]:
                continue
            terms = coeff[local, face].tolist()
            for a in range(d):
                loads[a][number] += int(sign[k, face]) * sum(
                    z * values[vtx][a] for z, vtx in zip(terms, nodes[k]) if z
                )
    return [[r for r, on in zip(row, free) if on] for row in loads]
