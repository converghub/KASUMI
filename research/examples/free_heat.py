"""Bracket the global minimax error for heat readings with unknown positive rates.

Set x = exp(-2 * rate * time_unit). A unit-energy spectrum is a probability
law on (0,1), and normalized cumulative heat at integer t is E[1 - x**t].
The upper bound applies to a + b.y for every reading y within the specified
absolute errors. Two finite spectra admit a common y, giving a lower bound
for any prediction rule. This global error bracket does not estimate the
error at a particular measured y or the error of a CFD discretization.

The exact solver allows up to 8 readings, times 1..32, 32-bit nonnegative
rational error bounds, 16 refinements and 4096 simplex pivots per LP.
The gap upper - lower measures remaining uncertainty about the optimum.
Pass the same times and noise with --verify FILE to check without any LP.
"""
import argparse
import json
from fractions import Fraction as Q
from math import comb
from pathlib import Path

from thermal import dot, linear_program, number, rational

MAX_ROUNDS = 16
MAX_KNOTS = 17 + 3 * MAX_ROUNDS
EDGE = Q(1, 2**24)


def adjacent(values):
    """Successive mesh endpoints, also on Apple's system Python 3.9."""
    for i in range(1, len(values)):
        yield values[i - 1], values[i]


def problem(samples, target, noise):
    if not isinstance(samples, (tuple, list)) or len(samples) > 8:
        raise ValueError("expected at most eight samples")
    times = list(samples)
    if any(type(t) is not int or not 1 <= t <= 32 for t in times + [target]):
        raise ValueError("times must be integers between 1 and 32")
    if noise is None:
        noise = [0] * len(times)
    if not isinstance(noise, (tuple, list)) or len(noise) != len(times):
        raise ValueError("supply one error bound per sample")
    eps = [rational(e) for e in noise]
    if any(e < 0 for e in eps):
        raise ValueError("error bounds must be nonnegative")
    return times, eps


def fit(times, target, eps, xs):
    def row(t):
        return [1 - x**t for x in xs]

    return linear_program([row(t) for t in times], row(target), eps)


def controls(times, target, b):
    """Bernstein coefficients of (1-x^T) - sum b_j (1-x^t_j) on [0,1]."""
    d = max([target] + times)
    powers = [Q(0)] * (d + 1)
    powers[0] = 1 - sum(b, Q(0))
    powers[target] = Q(-1)
    for t, v in zip(times, b):
        powers[t] += v
    return [sum(powers[k] * comb(i, k) / comb(d, k) for k in range(i + 1))
            for i in range(d + 1)]


def cells(knots, coeff, left=Q(0), right=Q(1)):
    """Split at dyadic midpoints by de Casteljau averaging."""
    mid = (left + right) / 2
    if mid not in knots:
        yield min(coeff), max(coeff), mid
        return
    lo, hi = [coeff[0]], [coeff[-1]]
    while len(coeff) > 1:
        coeff = [(a + b) / 2 for a, b in adjacent(coeff)]
        lo.append(coeff[0])
        hi.append(coeff[-1])
    yield from cells(knots, lo, left, mid)
    yield from cells(knots, hi[::-1], mid, right)


def optimize(times, target, eps, rounds):
    # Endpoints are legitimate extra constraints for the upper bound.
    # Keep the best valid rule, starting from the constant prediction 1/2.
    # Use at least m+2 candidate rates so the initial finite model need
    # not predict perfectly just because its catalogue is too small.
    size = 8 if len(times) < 8 else 16
    knots = {Q(i, size) for i in range(size + 1)}
    best = (Q(1, 2), Q(1, 2), [Q(0)] * len(times), [Q(0), Q(1)])
    for step in range(rounds + 1):
        xs = sorted(knots)
        _, _, a, b = fit(times, target, eps, xs)
        bounds = list(cells(knots, controls(times, target, b)))
        low = min(lo for lo, _, _ in bounds)
        high = max(hi for _, hi, _ in bounds)
        cost = dot(list(map(abs, b)), eps)
        upper = (high - low) / 2 + cost
        if upper < best[0]:
            best = upper, (high + low) / 2, b, xs
        # Tighten the mesh near the largest possible violations of the LP
        # rule. Subdivision is an efficiency heuristic, never a proof of fit.
        bias = max(abs(1 - x**target - a - dot(b, [1 - x**t for t in times])) for x in xs)
        gaps = sorted(((max(hi-a, a-lo) - bias, mid) for lo, hi, mid in bounds), reverse=True)
        if step == rounds or gaps[0][0] <= 0:
            break
        knots.update(mid for gap, mid in gaps[:3] if gap > 0)
    return best, sorted(knots)


def solve(samples, target, noise=None, rounds=8):
    times, eps = problem(samples, target, noise)
    if type(rounds) is not int or not 0 <= rounds <= MAX_ROUNDS:
        raise ValueError("refinement budget must be between 0 and 16")
    (upper, a, b, partition), xs = optimize(times, target, eps, rounds)
    # A finite strictly positive rate never reaches x=0 or x=1. Re-solve
    # inside the open interval to preserve even exact measurement equalities.
    xs[0], xs[-1] = EDGE, 1 - EDGE
    p, q, _, _ = fit(times, target, eps, xs)
    xs, p, q = zip(*((x, u, v) for x, u, v in zip(xs, p, q) if u or v))
    y = [sum((u+v) * (1 - x**t) / 2 for x, u, v in zip(xs, p, q)) for t in times]
    lower = sum((u-v) * (1 - x**target) / 2 for x, u, v in zip(xs, p, q))
    vectors = {"noise": eps, "x": xs, "p": p, "q": q, "y": y, "b": b, "partition": partition}
    proof = {key: list(map(str, vec)) for key, vec in vectors.items()}
    proof.update(samples=times, target=target, a=str(a), lower=str(lower), upper=str(upper))
    verify(times, target, eps, proof)
    return proof


def restricted_power(k, d, left, right):
    """Degree-d Bernstein coefficients of x^k on [left,right].

    With x = (1-z) left + z right, expand x^k ((1-z) + z)^(d-k)
    directly. This independent check needs no subdivision tree or optimizer.
    """
    left, right = Q(left), Q(right)
    terms = [comb(k, j) * left**(k-j) * right**j for j in range(k+1)]
    return [sum(terms[j] * comb(d-k, i-j) for j in range(max(0, i+k-d), min(i, k)+1)) / comb(d, i)
            for i in range(d+1)]


def verify(samples, target, noise, proof):
    """Verify both bounds against independently supplied experiment settings."""
    times, eps = problem(samples, target, noise)
    m, d = len(times), max(times + [target])

    def require(ok, label):
        if not ok:
            raise ValueError("invalid free-rate certificate: " + label)

    def vector(key, n):
        v = proof[key]
        require(type(v) is list and len(v) == n, key)
        return list(map(number, v))

    def nodes(key, size):
        v = proof[key]
        require(type(v) is list and size <= len(v) <= MAX_KNOTS, key)
        xs = vector(key, len(v))
        require(all(0 <= rational(x) <= 1 for x in xs) and xs == sorted(set(xs)), key)
        return xs

    require(type(proof) is dict and set(proof) ==
            {"samples", "target", "noise", "x", "p", "q", "y", "b", "a",
             "partition", "lower", "upper"}, "fields")
    require(type(proof["target"]) is int and proof["target"] == target
            and proof["samples"] == times and all(type(t) is int for t in proof["samples"])
            and vector("noise", m) == eps, "input mismatch")
    lower, upper = number(proof["lower"]), number(proof["upper"])
    require(0 <= lower <= upper <= Q(1, 2), "error bounds")
    xs = nodes("x", 1)
    require(0 < xs[0] and xs[-1] < 1, "finite positive rates")
    p, q, y = vector("p", len(xs)), vector("q", len(xs)), vector("y", m)

    def heat(weights, t):
        return 1 - dot(weights, [x**t for x in xs])

    for weights in (p, q):
        require(min(weights) >= 0 and sum(weights) == 1, "probability")
        for t, value, e in zip(times, y, eps):
            require(abs(heat(weights, t) - value) <= e, "common reading")
    require(heat(p, target) - heat(q, target) == 2 * lower, "lower witness")
    knots = nodes("partition", 2)
    require(knots[0] == 0 and knots[-1] == 1, "coverage")
    a, b = number(proof["a"]), vector("b", m)
    cost = dot(list(map(abs, b)), eps)
    bias = Q(0)
    for left, right in adjacent(knots):
        powers = {t: restricted_power(t, d, left, right) for t in set(times + [target])}
        for i in range(d + 1):
            value = 1 - powers[target][i] - a - dot(b, [1 - powers[t][i] for t in times])
            bias = max(bias, abs(value))
    require(bias + cost == upper, "Bernstein upper bound")


def parse(text):
    def unique(pairs):
        obj = dict(pairs)
        if len(obj) != len(pairs):
            raise ValueError("duplicate JSON field")
        return obj

    return json.loads(text, object_pairs_hook=unique)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", nargs="*", type=int, default=[])
    parser.add_argument("--target", required=True, type=int)
    parser.add_argument("--noise", nargs="*", help="absolute bounds, default zero")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--rounds", type=int, help="refinements, default 8")
    mode.add_argument("--verify", type=Path, help="check a saved JSON certificate")
    args = parser.parse_args()
    try:
        if args.verify:
            proof = parse(args.verify.read_text(encoding="utf-8"))
            verify(args.samples, args.target, args.noise, proof)
            print(f"PASS: {proof['lower']} <= minimax error <= {proof['upper']}")
        else:
            proof = solve(args.samples, args.target, args.noise,
                          8 if args.rounds is None else args.rounds)
            print(json.dumps(proof, indent=2))
    except (ValueError, OSError, RecursionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
