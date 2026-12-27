#!/usr/bin/env python3
"""Independent rational cross-checks for the finite-width theorem and Lean line protocol.

The formulas use the Taylor coefficients of Chebyshev T and Bernoulli polynomials.
No implementation of the Lean triangular solver or the Lean power test is imported.
"""
from __future__ import annotations

import argparse
import sys
import random
import subprocess
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def check(test, why):
    if not test:
        raise AssertionError(why)


def frac(a):
    x = Q(a)
    return f"{x.numerator}/{x.denominator}"


def dot(a, x):
    y = Q()
    for value in reversed(a):
        y = y * x + value
    return y


@lru_cache(None)
def bernoulli(k):
    if k == 0:
        return Q(1)
    return -sum(comb(k + 1, i) * bernoulli(i) for i in range(k)) / (k + 1)


@lru_cache(None)
def taylor(n, j):
    # Coefficient of z^j in T_n(1-2z), from the differential equation.
    return Q(n * (-4)**j * factorial(n + j - 1), factorial(2*j) * factorial(n - j))


@lru_cache(None)
def threshold(n):
    # B_1(1) = 1/2. The other B_j(1) agree with B_j(0).
    return [taylor(n, j) * (Q(1, 2) if j == 1 else bernoulli(j))
            for j in range(n + 1)]


def cost(n, d):
    return Q(2*(n + 1), 4**n) * d * (1-d)**n


def check_width(n, d):
    r = d / (1-d)
    k = n*n*r
    # Use the first-root isolating interval. Larger r may give a positive sign again.
    return k <= 1 or (n >= 2 and k < Q(4, 3) and dot(threshold(n), r) >= 0)


def pair(n, r):
    return r / (1+r), dot(threshold(n), r)


def isolate(n, places=8):
    if n == 1:
        return Q(1, 2), Q(1, 2)
    units = 10**places
    lo, hi = 0, units//2
    check(not check_width(n, Q(hi, units)), n)
    while hi - lo > 1:
        mid = (lo + hi)//2
        if check_width(n, Q(mid, units)):
            lo = mid
        else:
            hi = mid
    return Q(lo, units), Q(hi, units)


def design(n, d):
    r = d/(1-d)
    p = [Q() for _ in range(n + 2)]
    scale = (-1)**n * cost(n, d)
    for j in range(n + 1):
        a = taylor(n, j) * r**j / (j + 1)
        for k in range(1, j + 2):
            p[k] += scale * a * comb(j + 1, k) * bernoulli(j + 1-k) / d**k
    check(p[-1] == 1 and p[0] == 0, (n, d, p))
    # Re-expand every coefficient of the step using the binomial theorem.
    for j in range(n + 1):
        v = sum(p[k]*d**k*comb(k, j) for k in range(j + 1, n + 2))
        check(v == scale*taylor(n, j)*r**j, ("step", n, d, j))
    up = sum(k * c * d**(k-1) for k, c in enumerate(p) if k)
    check(d * up == scale*dot(threshold(n), r), ("derivative", n, d))
    return p


def objective(n, d, readings, moments, errors, p):
    z = sum(dot(p, y) for y in readings) - sum(p[i]*moments[i-1] for i in range(1, n+1))
    box = sum(abs(p[i])*errors[i-1] for i in range(1, n+1))
    raw = len(readings)*cost(n, d)
    return [z, raw + box, raw, box]


def radius(N, lo, hi, time, x):
    # Equivalent closed form for state_1 using the roots of lambda^2-(b+2u)lambda+u².
    b, u = lo+3, (hi-lo)*x/4
    s = sum((-u*u)**k * (b+2*u)**(N-1-2*k) * comb(N-1-k, k)
            for k in range((N+1)//2))
    return 32*time * 4*N*u**N / (b*(b+4*u)*s)


def advise(N, x):
    n = N-1
    k, d = 1, Q(1, 2)
    limit = x**N/(4*N)
    while not (check_width(n, d) and d * (1-d)**n <= limit):
        k += 1
        d /= 2
    prev = 2*d
    w = prev if prev < 1 and check_width(n, prev) else min(prev, Q(1, n*n+1))
    return k, d, "minimum" if w*(1-w)**n > limit else "restricted"


def collect():
    rows, expected = [], []
    checks = dict(probe=0, design=0, read=0, fraction=0, target=0, rejected=0, pairs=0)

    def add(row, reply, category=None):
        rows.append(row)
        expected.append(reply)
        checks[category or row.split()[0]] += 1

    def ok(values):
        return "ok " + " ".join(map(frac, values))

    rand = random.Random(273)
    for n in [*range(1, 17), 23, 31, 47, 63]:
        lo, hi = isolate(n)
        ds = {lo, hi, Q(1, 2*n*n), Q(1, 1+n*n), Q(4, 3*n*n+4),
              Q(1, 2), Q(1, 3), Q(9, 10), Q(1, 2**(n+5))}
        for d in sorted(ds):
            good = check_width(n, d)
            v = dot(threshold(n), d/(1-d))
            prefix = f"{n+1} {frac(d)}"
            add("probe " + prefix, f"ok {str(good).lower()} {frac(v)} {frac(cost(n,d))}")
            p = design(n, d)
            add("design " + prefix, ok([cost(n,d)] + p) if good else "outside")
            if not good:
                continue
            if n < 12:
                # Inner widths, plus the two end pairs that attain the optimum.
                for i in range(13):
                    step = d*i/12
                    for j in range(21):
                        x = j*(1-step)/20
                        value = abs(dot(p, x+step)-dot(p, x))
                        check(value <= cost(n, d), ("pair", n, d, x, step, value))
                        if j in (0, 20) and i == 12:
                            check(value == cost(n, d), ("endpoint", n, d))
                        checks["pairs"] += 1
            if n > 16:
                continue
            truth = [Q(rand.randint(0, 64), 64) for _ in range(n+1)]
            reported = [max(Q(0), min(Q(1), x+d*Q(rand.randint(-8,8),8))) for x in truth]
            errors = [Q(rand.randint(0, 7), 2**(12+i)) for i in range(n)]
            moments = [sum(u**(i+1) for u in truth)+err*rand.choice([-1,0,1])
                       for i, err in enumerate(errors)]
            result = objective(n, d, reported, moments, errors, p)
            check(abs(result[0]-sum(u**(n+1) for u in truth)) <= result[1],
                  ("measurement", n, d, result))
            tokens = " ".join(map(frac, reported + moments + errors))
            add("read " + prefix + " " + tokens, ok(result))

    for N in [2, 3, 4, 5, 7, 10, 16, 20]:
        for x in [Q(1, 5), Q(7, 8), Q(99, 100), Q(99999, 100000)]:
            lo, hi, time = Q(2), Q(10), Q(1, 128)
            r = radius(N, lo, hi, time, x)
            k, d, verdict = advise(N, x)
            solution = f"ok {frac(r)} {k} {frac(d)} {frac(cost(N-1,d))} {verdict}"
            add(f"fraction {N} 2 10 1/128 {frac(x)}", solution)
            add(f"target {N} 2 10 1/128 {frac(r)}", solution)
    for row, reply in [
        ("read 3 1/16 0 1 7/16 3/2 145/128 0 0",
         "ok 31773/32768 2025/32768 2025/32768 0/1"),
        ("read 3 1/16 0 0 0 3/16 3/256 0 0",
         "ok -2001/32768 2025/32768 2025/32768 0/1"),
        ("read 3 1/16 0 0 0 7/32 1/128 1/32 1/256",
         "ok -5245/65536 5293/65536 2025/32768 1243/65536"),
    ]:
        add(row, reply)
    for row, reply in [
        ("read 3 1/3 0 0 0 0 0 0 0", "outside"),
        ("read 3 1/16 0 0 0 0 - 0 0", "malformed"),
        ("read 3 1/16 0 0 0 0 0 0", "malformed"),
        ("read 3 1/16 0 0 0 0 0 0 0 0", "malformed"),
        ("read 3 1/16 0 0 0 0 0 -1/2 0", "domain"),
        ("read 3 1/16 0 3/2 0 0 0 0 0", "domain"),
        ("design 1 1/2", "domain"), ("design 2 0", "domain"),
        ("design 2 1", "domain"), ("design 4 /2", "malformed"),
        ("design 4 -/2", "malformed"), ("design 4 1/0", "malformed"),
        ("design 4 0.1", "malformed"), ("probe 4 1/2/3", "malformed"),
        ("probe 2 -1", "domain"), ("target 3 2 10 1/128 0", "domain"),
        ("fraction 3 2 10 1/128 1", "domain"), ("fraction 3 2 2 1/128 1/3", "domain"),
        ("fraction 3 2 10 0 1/2", "domain"), ("fraction 3 2 10 1/100 1/2", "domain"),
        ("fraction 3 1 10 1/128 1/2", "domain"), ("x 3 1/2", "malformed"),
    ]:
        add(row, reply, "rejected")
    # A strict short-step violation of the best fixed-step candidate.
    d = Q(1, 3)
    p = design(2, d)
    check(dot(p, Q(1, 4))-dot(p, 0) == Q(35, 576) > cost(2, d), "counterexample")
    return rows, expected, checks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", action="store_true", help="display bracket data only")
    parser.add_argument("--lean", nargs="+", default=[sys.executable,str(ROOT.parent/"run.py"),"finite-width"],
                        help="command to run the Lean example, last option")
    opt = parser.parse_args()
    if opt.table:
        print("n lower upper")
        for n in [1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 24, 32, 48, 64]:
            lo, hi = isolate(n)
            print(n, f"{float(lo):.8f}", f"{float(hi):.8f}")
        return
    rows, expected, checks = collect()
    run = subprocess.run(opt.lean, text=True, input="\n".join(rows)+"\n",
                         capture_output=True, check=False, timeout=360)
    check(run.returncode == 0 and not run.stderr,
          ("Lean example exit", run.returncode, run.stdout[:1500], run.stderr[:1500]))
    replies = run.stdout.splitlines()
    check(len(replies) == len(rows), ("response count", len(replies), len(rows)))
    for i, (row, a, b) in enumerate(zip(rows, replies, expected)):
        check(a == b, (i, row, "observed", a, "expected", b))
    print(f"{len(rows)} exact Lean replies matched", checks)
    print("Strict failure of the fixed-step formula at N=3, d=1/3: 35/576 > 1/18.")


if __name__ == "__main__":
    main()
