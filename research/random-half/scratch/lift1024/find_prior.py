"""Optional numerical search. This is never invoked by the proof or exact replay.

Preserve a fixed candidate when a different solver returns a different optimum.
The row x in the output has a mass per subset, not per row.
"""

import argparse
import json
from math import comb
from pathlib import Path

import numpy as np
from drift import data, fee_at, tide
from scipy import sparse
from scipy.optimize import linprog
from scipy.special import gammaln

N = 10240


def search(v, rings):
    m, k, _, _, _, c, mean, u, J, L, _, eps, *_ = tide.stats(v)
    M = m
    offsets = np.rint(np.arange(rings + 1) * M / rings)
    steps = np.r_[-offsets[:0:-1], offsets]
    n = N - k
    # Widen candidate error only after the discrete distribution is fixed.
    j = (k + 1 - v["width"]) // 2
    counts = np.arange(j, j + v["width"])[None, :]
    y = N // 2 + steps[:, None]

    def g(z):
        return gammaln(z + 1)

    def logc(z, w):
        return g(z) - g(w) - g(z - w)

    odds = np.exp(logc(k, counts) + logc(n, y - counts) - logc(N, y))
    high = float(269 * c)
    centers = np.r_[steps * float(u) + high, steps * float(u) - high]
    losses = np.maximum(high, abs(centers[:, None] - float(u) * steps[None, :]))
    # Each breakpoint gives a linear upper bound on the guaranteed loss.
    costs = (losses[:, None, :] * odds.T[None, :, :]).reshape(-1, len(steps))
    costs = np.column_stack(
        [costs[:, rings], (costs[:, rings + 1 :] + costs[:, rings - 1 :: -1]) / 2]
    )
    columns = len(counts[0])
    identity = sparse.vstack([sparse.eye(columns)] * len(centers))
    lower = sparse.hstack([-sparse.csr_matrix(costs), identity])
    obj = np.r_[
        np.array(
            [
                float(
                    eps + (mean * (m + int(i)) + 2 * J - eps) * fee_at(int(i) + m) + L
                )
                for i in offsets
            ]
        ),
        -np.ones(columns),
    ]
    lp = linprog(
        obj,
        lower,
        np.zeros(costs.shape[0]),
        A_eq=np.r_[np.ones(rings + 1), np.zeros(columns)][None, :],
        b_eq=[1.0],
    )
    assert lp.success
    book = []
    for y, r in zip(lp.x[: rings + 1], offsets):
        r = int(r)
        b = round(
            y * 1.0e11 * (comb(N, N // 2) / comb(N, N // 2 + r)) / (2 if r else 1)
        )
        if b:
            book += [[int(x), b] for x in {m - r, m + r}]
    gap = -lp.fun
    return gap, sorted(book)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--k", type=int, default=3725)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    assert 3600 <= args.k <= 3740
    inp = {"k": args.k, "width": 281 + args.k % 2, "error": "512.0001"}
    gap, candidates = search({**data, **inp}, 43)
    print("Floating estimate at 512.0001 for", args.k, "reads", gap)
    print("Support", len(candidates))
    if args.out:
        with args.out.open("x") as f:
            json.dump({**inp, "error": "512.02", "prior": candidates}, f, indent=2)
            f.write("\n")
