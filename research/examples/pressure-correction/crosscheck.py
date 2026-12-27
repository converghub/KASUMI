#!/usr/bin/env python3
"""Replay native and radix-two FFTs. Check the exact change in measured work.

This experiment is separate from all solver timings. It uses unbounded Python
integers to recompute differences of quadratic forms directly from binary64
arrays, independently of residuals and the signed-work accumulators.
"""
import argparse
import csv
import os
from fractions import Fraction as Q
from pathlib import Path
import sys
import tempfile

from check import BUILD, DATA, HERE, index, pressure, require, rows

for env in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[env] = "1"

import numpy as np

sys.path.insert(0, str(HERE / "grid"))
from cascade_adaptive_bench import (CASES, HOLDOUT, compile_lib, compile_adaptive,
                                    digest, make_step)


def lift(x, exponent):
    """All multiplications by powers of two must preserve every input bit of value."""
    require(x.dtype == np.float64 and np.isfinite(x).all(), "nonfinite field")
    scaled = np.ldexp(x, exponent)
    require(np.isfinite(scaled).all() and np.array_equal(x, np.ldexp(scaled, -exponent))
            and np.array_equal(np.trunc(scaled), scaled), "inexact scaling", exponent)
    return scaled


def quadratic(data, first, second):
    """Return the predictor energy and F(second) - F(first), as exact rationals."""
    rho, storage, u = data
    p, f = first
    v, g = second
    require(p.shape == v.shape == rho.shape == storage.shape and f.shape == g.shape ==
            u.shape == (3, *rho.shape), "shape")
    require((rho > 0).all() and (storage >= 0).all() and
            all(not field[0, -1].any() for field in (u, f, g)), "domain")
    d = lift(rho, 64)
    predictor, face = 0, 0
    for axis in range(3):
        # The rolled x seam multiplies three zero wall values.
        arrays = (d, np.roll(d, -1, axis=axis),
                  lift(u[axis], 96), lift(f[axis], 96), lift(g[axis], 96))
        for i, j, a, b, c in zip(*(map(int, x.flat) for x in arrays), strict=True):
            predictor += (i+j)*a*a
            face += (i+j)*(b-c)*(b+c)
    # The factor 1/4 includes 1/2 from work and 1/2 from the harmonic resistance.
    normal = 1 << (64+2*96+2)
    period = (lift(storage, 128), lift(p, 96), lift(v, 96))
    cell = sum(i*(j-k)*(j+k) for i, j, k in zip(*(map(int, x.flat) for x in period), strict=True))
    return Q(predictor, normal), Q(face, normal) + Q(cell, 1 << (128+2*96+1))


def selfcheck():
    """A small, independent rational sum over explicit edges and diagonal entries."""
    rng = np.random.default_rng(27122026)
    for shape in ((1, 2, 3), (4, 3, 6), (3, 4, 4)):
        rho = rng.uniform(1., 1000., shape)
        s = rng.uniform(.25, 2., shape)
        p, v = rng.standard_normal((2, *shape))
        u, f, g = rng.standard_normal((3, 3, *shape))
        for field in (u, f, g):
            field[0, -1] = 0
        start = Q(0)
        change = Q(0)
        for i in np.ndindex(shape):
            change += Q(s[i])*(Q(p[i])**2-Q(v[i])**2)/2
            for a in range(3):
                if a == 0 and i[a]+1 == shape[a]:
                    continue
                j = list(i)
                j[a] = (i[a]+1) % shape[a]
                k = (a, *i)
                weight = (Q(rho[i])+Q(rho[tuple(j)]))/4
                start += weight*Q(u[k])**2
                change += weight*(Q(f[k])**2-Q(g[k])**2)
        require(quadratic((rho, s, u), (p, f), (v, g)) == (start, change), "rational control")
    for bad in (np.inf, np.nan, 2.**-110):
        try:
            lift(np.array([bad]), 96)
        except ValueError:
            continue
        raise ValueError("bad lift accepted")
    print("Passed three direct rational checks and three scaling controls", flush=True)


def solve(plan, data, archived, key):
    obj, cert, _, report = plan.solve(data)
    row = archived[key]
    require(row["method"] == report["method"] and row["sign"] == report["sign"]
            and Q(row["iterations"]) == Q(report["its"])
            and row["max_equation"] == report["equation_upper"], "replay changed", key)
    for field, val in (("state", digest(obj.p, obj.f)), ("witness", digest(cert.h)),
                       ("bins", digest(cert.log)), ("extended", digest(cert.var))):
        require(row[field+"_sha256"] == val, field, key)
    return (obj.p, obj.f), report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="new directory to create for the binaries and CSV")
    parser.add_argument("--test", action="store_true", help="only run the small rational controls")
    args = parser.parse_args()
    selfcheck()
    if args.test:
        return
    if args.out is None:
        BUILD.mkdir(exist_ok=True, parents=True)
        out = Path(tempfile.mkdtemp(prefix="crosscheck-", dir=BUILD))
    else:
        out = args.out.resolve()
        out.mkdir(parents=True)
    tests = pressure()
    archives = [index(rows(DATA / (k+".csv")), "case", "frame") for k in ("native", "portable")]
    integers = compile_adaptive(out)
    solvers = [compile_lib(out, portable=p) for p in (False, True)]
    require([s.band_accelerate() for s in solvers] == [1, 0], "vDSP and portable paths required")
    finished, changes = set(), 0
    with (out / "crosscheck.csv").open("x", newline="") as stream:
        table = csv.writer(stream, lineterminator="\n")
        table.writerow(("case", "frame", "native_lower", "native_upper", "portable_lower",
                        "portable_upper", "predictor_energy", "portable_minus_native"))
        for c in CASES + HOLDOUT:
            plans = [make_step(s, integers, c, "adaptive") for s in solvers]
            try:
                for i in range(c.steps):
                    key = (c.name, str(i))
                    ref = tests[*key, "adaptive"]
                    data = c.data(i)
                    require(key not in finished and ref["input_sha256"] == digest(*data), "input", key)
                    a, x = solve(plans[0], data, archives[0], key)
                    b, y = solve(plans[1], data, archives[1], key)
                    require(ref["input_sha256"] == digest(*data), "modified input", key)
                    e, delta = quadratic(data, a, b)
                    fields = ("signed_error_lower", "signed_error_upper")
                    require(all(x[k] == ref[k] for k in fields), "native interval", key)
                    values = [r[k] for r in (x, y) for k in fields]
                    l, h, u, v = map(Q, values)
                    require(e > 0 and max(l, u-delta) <= min(h, v-delta), "inconsistent", key)
                    table.writerow((*key, *values, e, delta))
                    finished.add(key)
                    changes += x["sign"] != y["sign"]
                stream.flush()
                print(c.name, "matched", len(finished), "pairs with", changes, "sign changes", flush=True)
            finally:
                for plan in plans:
                    plan.close()
    require(finished == set(archives[0]) == set(archives[1]), "coverage")
    print("Exact work differences", out / "crosscheck.csv")


if __name__ == "__main__":
    main()
