#!/usr/bin/env python3
"""Exact independent checks for the endpoint response.

The polynomial is reconstructed from integer-step samples by Newton interpolation.
No triangular coefficient solver, Lean calculations, or Bernoulli expansion are used.
"""
from __future__ import annotations

import argparse
import sys
import random
import subprocess
from fractions import Fraction as Q
from functools import lru_cache
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def check(valid, message):
    if not valid:
        raise AssertionError(message)


def fmt(x):
    x = Q(x)
    return f"{x.numerator}/{x.denominator}"


def poly(a, x):
    y = Q()
    for value in reversed(a):
        y = y * x + value
    return y


def translate(a, t):
    """Coefficients of (X-t) times the polynomial with coefficients a."""
    out = [Q()] * (len(a) + 1)
    for i, c in enumerate(a):
        out[i] -= c * t
        out[i+1] += c
    return out


def chebyshev(n, x):
    x = Q(x)
    a, b = Q(1), x
    for _ in range(n):
        a, b = b, 2*x*b-a
    return a


def radius(n, d):
    return Q(2*(n+1), 4**n)*d*(1-2*d)**n


@lru_cache(None)
def sample(n, d):
    """Return monic polynomial, boundary derivative, eligibility and half-cost."""
    h = 2*d
    r = h/(1-h)
    values = [Q()]
    for j in range(n + 1):
        values.append(values[-1] + chebyshev(n, 1-2*r*j))
    coeffs = [Q()] * (n+2)
    basis = [Q(1)]
    for k in range(n+2):
        for i, c in enumerate(basis):
            coeffs[i] += values[0] * c
        values = [b-a for a, b in zip(values, values[1:])]
        basis = [c/(k+1) for c in translate(basis, k)]
    slope = sum(i*c for i, c in enumerate(coeffs))
    allowed = n*n*r <= 1 or (n >= 2 and n*n*r < Q(4, 3) and slope >= 0)
    half = radius(n, d)
    amplitude = (-1)**n * 2*half
    p = tuple(c*amplitude/h**i for i, c in enumerate(coeffs))
    check(p[0] == 0 and p[-1] == 1, ("monic", n, d))
    for u in [Q(-3,4), Q(3,7), Q(11,9)]:
        t = h*u
        check(poly(p, t+h)-poly(p, t) == amplitude*chebyshev(n, 1-2*r*u),
              ("identity outside integer samples", n, d, t))
    return p, slope, allowed, half


def center(p, d, v):
    left, right = max(0, v-d), min(1, v+d)
    return left, right, (poly(p, left)+poly(p, right))/2


def physical(N, lo, hi, time, x):
    b, u = lo+3, (hi-lo)*x/4
    # Closed form for the first state from its order-two recurrence.
    s = sum((-u*u)**k * (b+2*u)**(N-1-2*k) * comb(N-1-k, k)
            for k in range((N+1)//2))
    return 128*time*N*u**N / (b*(b+4*u)*s)


def advise(N, x):
    n = N-1
    j, d = 2, Q(1, 4)
    cap = x**N/(4*N)
    while not (sample(n, d)[2] and d*(1-2*d)**n <= cap):
        j += 1
        d /= 2
    w = min(2*d, Q(1, 2*N))
    verdict = "minimum" if w*(1-2*w)**n > cap else "restricted"
    return j, d, verdict, w


def grid():
    """Use split derivatives with prescribed rational roots, independent of design."""
    total = 0
    for mesh in [[8], [8, 16], [8, 16, 24], [9, 20, 28, 42], [10, 19, 27, 35, 44, 57]]:
        d = [Q(1)]
        for k in mesh:
            d = translate(d, Q(k, 8))
        p = [Q(37, 11)]+[v/(i+1) for i, v in enumerate(d)]
        values = [poly(p, Q(i, 8)) for i in range(mesh[-1] + 9)]
        cost = max(abs(values[i]-values[j]) for j in range(len(values))
                   for i in range(max(0, j-8), j+1))
        for b in range(len(values)):
            for a in range(max(0, b-8), b+1):
                for x in range(a, b+1):
                    check(abs(2*values[x]-values[a]-values[b]) <= cost,
                          ("split derivative", mesh, a, x, b))
                    total += 1
    return total

def bracket(n):
    if n == 1:
        return {Q(1, 4), Q(1, 4)+Q(1, 10**8)}
    lower, upper = 0, 25_000_000
    while upper-lower > 1:
        mid = (upper+lower)//2
        if sample(n, Q(mid, 10**8))[2]:
            lower = mid
        else:
            upper = mid
    return {Q(lower, 10**8), Q(upper, 10**8)}


def collect():
    rows, expected = [], []
    counts = dict(probe=0, design=0, single=0, read=0, fraction=0, target=0,
                  rejected=0, windows=0, contacts=0, saturated=0, grid=grid())

    def add(row, reply, category=None):
        rows.append(row)
        expected.append(reply)
        counts[category or row.split()[0]] += 1

    def ok(values):
        return "ok " + " ".join(map(fmt, values))

    rng = random.Random(51835)
    for n in [*range(1, 13), 15, 23, 31, 47, 63]:
        ds = {Q(1, 2*(n*n+1)), Q(1, 4*n*n), Q(2, 3*n*n+4), Q(1, 4), Q(9, 20)}
        if n < 13:
            ds |= bracket(n)
        for d in sorted(ds):
            p, slope, allowed, half = sample(n, d)
            base = f"{n+1} {fmt(d)}"
            add("probe " + base, f"ok {str(allowed).lower()} {fmt(slope)} {fmt(half)}")
            add("design " + base, ok([half, *p]) if allowed else "outside")
            if not allowed:
                add("single " + base + " 0", "outside")
                continue
            check(half < Q(2*(n+1), 4**n)*d*(1-d)**n, ("improvement", n, d))
            for v in sorted({Q(0), d, Q(1,2), 1-d, Q(1)}):
                a, b, result = center(p, d, v)
                add(f"single {base} {fmt(v)}", ok([a, b, result, half]))
            for v in (d, 1-d):
                a, b, result = center(p, d, v)
                for x in (a, b):
                    check(abs(poly(p, x)-result) == half, ("contact", n, d, x, v))
                    counts["contacts"] += 1
            if n < 13:
                # Include reports whose confidence intervals cross the two edges.
                for v in [d/2, 1-d/2] + [Q(i, 20) for i in range(21)]:
                    a, b, result = center(p, d, v)
                    for i in range(17):
                        x = a + (b-a)*i/16
                        check(abs(poly(p, x)-result) <= half, ("window", n, d, v, x))
                        counts["windows"] += 1
            if n > 23:
                continue
            for stage, m in enumerate([1, n+1, 2*n+3]):
                errors = [Q(rng.randint(1,8), 2**(k+11)) for k in range(n)]
                if stage == 1:
                    truth = [Q(rng.randint(0,64),64) for _ in range(m)]
                    raw = [max(Q(0), min(Q(1), x+d*Q(rng.randint(-7,7),7))) for x in truth]
                    shifts = [rng.choice([-1,0,1]) for _ in errors]
                else:
                    truth = [2*d if stage == 0 else Q(0)] * m
                    raw = [d]*m
                    signed = 1 if poly(p, truth[0]) > center(p, d, d)[2] else -1
                    shifts = [signed*(1 if c >= 0 else -1) for c in p[1:-1]]
                moments = [sum(x**(k+1) for x in truth) + e*s
                           for k,(e,s) in enumerate(zip(errors,shifts))]
                estimate = sum(center(p,d,v)[2] for v in raw) - sum(
                    a*h for a,h in zip(p[1:-1], moments))
                surcharge = sum(abs(a)*e for a,e in zip(p[1:-1],errors))
                cost = m*half+surcharge
                actual = abs(estimate-sum(x**(n+1) for x in truth))
                check(actual <= cost, ("noisy", n, d, m))
                if stage != 1:
                    check(actual == cost, ("surcharge equality", n, d, m))
                    counts["saturated"] += 1
                tokens = " ".join(map(fmt, raw+moments+errors))
                add(f"read {base} {m} {tokens}", ok([estimate,cost,m*half,surcharge]))

    for N in [2, 3, 4, 5, 7, 10, 16, 20]:
        for x in [Q(1,5), Q(5,6), Q(7,8), Q(99,100), Q(99999,100000)]:
            r = physical(N, Q(2), Q(10), Q(1,128), x)
            k, d, verdict, w = advise(N, x)
            solution = (f"ok {fmt(r)} {k} {fmt(d)} {fmt(radius(N-1,d))} "
                        f"{verdict} {fmt(w)} {fmt(radius(N-1,w))}")
            add(f"fraction {N} 2 10 1/128 {fmt(x)}", solution)
            add(f"target {N} 2 10 1/128 {fmt(r)}", solution)
    for row, reply in [
        ("read 3 1/16 3 0 1 7/16 3/2 145/128 0 0",
         "ok 7917/8192 441/8192 441/8192 0/1"),
        ("read 3 1/16 3 1/16 1/16 1/16 3/8 3/64 0 0",
         "ok -393/8192 441/8192 441/8192 0/1"),
        ("read 3 1/16 3 1/16 1/16 1/16 13/32 11/256 1/32 1/256",
         "ok -1117/16384 1213/16384 441/8192 331/16384"),
    ]:
        add(row, reply)
    for row, reply in [
        ("read 3 1/8 1 0 0 0 0 0", "outside"),
        ("read 3 1/16 1 0 0 - 0 0", "malformed"),
        ("read 3 1/16 2 0 0 0 0 0", "malformed"),
        ("read 3 1/16 1 0 0 0 0 0 0", "malformed"),
        ("read 3 1/16 1 0 0 0 -1/2 0", "domain"),
        ("read 3 1/16 1 3/2 0 0 0 0", "domain"),
        ("read 3 1/16 0 0 0 0 0", "domain"),
        ("read 3 1/16 1/1 0 0 0 0 0", "malformed"),
        ("single 3 1/16 -1/10", "domain"), ("single 2 1/4 0 1", "malformed"),
        ("design 1 1/2", "domain"), ("design 2 0", "domain"),
        ("design 2 1/2", "domain"), ("design 4 /2", "malformed"),
        ("design 4 -/2", "malformed"), ("design 4 1/0", "malformed"),
        ("design 4 0.1", "malformed"), ("probe 4 1/2/3", "malformed"),
        ("probe 2 -1", "domain"), ("target 3 2 10 1/128 0", "domain"),
        ("fraction 3 2 10 1/128 1", "domain"), ("fraction 3 2 2 1/128 1/3", "domain"),
        ("fraction 3 2 10 0 1/2", "domain"), ("fraction 3 2 10 1/100 1/2", "domain"),
        ("fraction 3 1 10 1/128 1/2", "domain"), ("x 3 1/2", "malformed"),
    ]:
        add(row, reply, "rejected")
    # The best global response may miss the observation-wise center.
    p, _, _, half = sample(1,Q(1,4))
    a,b,result = center(p, Q(1,4), Q(1,2))
    local = (poly(p,a)+poly(p,Q(1,2)))/2
    check(poly(p,a) == poly(p,b) == result == Q(-3,16) and local == Q(-7,32)
          and half == Q(1,8), "local center")
    check(abs(poly(p,Q(1,2))-center(p,Q(1,2),Q(1,2))[2]) > Q(1,8), "wrong window")
    return rows, expected, counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", nargs="+", default=[sys.executable,str(ROOT.parent/"run.py"),"endpoint-response"],
                        help="command for the Lean example, last option")
    opt = parser.parse_args()
    rows, expected, counts = collect()
    run = subprocess.run(opt.lean, text=True, input="\n".join(rows)+"\n",
                         capture_output=True, check=False, timeout=360)
    check(run.returncode == 0 and not run.stderr,
          ("Lean example exit", run.returncode, run.stdout[:1500], run.stderr[:1500]))
    replies = run.stdout.splitlines()
    check(len(replies) == len(rows), ("response count", len(replies), len(rows)))
    for i, (row, a, b) in enumerate(zip(rows, replies, expected)):
        check(a == b, (i, row, "observed", a, "expected", b))
    print(f"{len(rows)} exact Lean replies matched", counts)
    print("Quadratic boundary cases confirmed, including the failure of an over-wide interval.")


if __name__ == "__main__":
    main()
