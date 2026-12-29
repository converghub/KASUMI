"""Exact conditional heat forecasts or a certificate of incompatible readings.

Pass exp(-t_j) and exp(-T) as --samples and --target. Supply measured heat
fractions as --readings, with optional absolute errors --noise. All inputs
are rational. The fixed rates, unit initial energy and input limits match
thermal.py (12 modes, 8 samples, 32-bit fractions, 4096 pivots per LP).
"""
import argparse
from fractions import Fraction as Q
import json
import re
import sys

from thermal import dot, number, problem, rational, response, simplex


def inputs(samples, target, readings, noise, modes):
    xs, z, eps, n = problem(samples, target, noise, modes)
    if not isinstance(readings, (tuple, list)) or len(readings) != len(xs):
        raise ValueError("supply one reading per sample")
    return xs, z, [rational(y) for y in readings], eps, n


def verify(samples, target, readings, noise, modes, proof):
    """Check the endpoints or separation directly, without solving any LP."""
    xs, z, ys, eps, n = inputs(samples, target, readings, noise, modes)
    m = len(xs)

    def require(ok, label):
        if not ok:
            raise ValueError("invalid conditional certificate: " + label)

    def vector(values, length):
        require(type(values) is list and len(values) == length, "vector")
        return list(map(number, values))

    require(type(proof) is dict and proof.get("status") in ("feasible", "infeasible"), "status")
    possible = proof["status"] == "feasible"
    keys = {"modes", "samples", "target", "readings", "noise", "status"}
    keys.update(("interval", "midpoint", "radius", "lower", "upper") if possible
                else ("separator", "margin"))
    require(set(proof) == keys, "fields")
    require(type(proof["modes"]) is int and proof["modes"] == n and
            proof["target"] == str(z) and vector(proof["samples"], m) == xs and
            vector(proof["readings"], m) == ys and vector(proof["noise"], m) == eps,
            "input mismatch")

    A = [response(x, n) for x in xs]
    f = response(z, n)

    def residuals(b):
        # For any feasible p, the p-weighted average is at most zero.
        ceiling = dot(b, ys) + dot(list(map(abs, b)), eps)
        return [dot(b, [row[i] for row in A]) - ceiling for i in range(n)]

    if not possible:
        margin = number(proof["margin"])
        require(min(residuals(vector(proof["separator"], m))) == margin > 0, "separation")
        return

    lo, hi = vector(proof["interval"], 2)
    require(lo <= hi and number(proof["midpoint"]) == (hi + lo) / 2
            and number(proof["radius"]) == (hi - lo) / 2, "interval")
    for name, value, sign in (("lower", lo, -1), ("upper", hi, 1)):
        witness = proof[name]
        require(type(witness) is dict and set(witness) == {"p", "b"}, name)
        p = vector(witness["p"], n)
        require(min(p) >= 0 and sum(p) == 1, "probability")
        require(all(abs(dot(A[j], p) - ys[j]) <= eps[j] for j in range(m)), "readings")
        require(dot(f, p) == value, "attainment")
        bounds = residuals(vector(witness["b"], m))
        require(all(sign * (f[i] - value) <= bounds[i] for i in range(n)), "dual bound")


def solve(samples, target, readings, noise=None, modes=None):
    """Optimize on a truncated cone, using the origin as a feasible start.

    For nonnegative p of mass s <= 1, impose |A p - s y| <= s eps.
    Every nonzero feasible point rescales to unit mass. Both objectives
    1 +/- f_i are strictly positive, so an optimum has mass 1 or the
    cone consists of zero. In the latter case the dual yields a strict
    separator between all mode mixtures and the measurement box.
    """
    xs, z, ys, eps, n = inputs(samples, target, readings, noise, modes)
    A = [response(x, n) for x in xs]
    f = response(z, n)
    rows = [[Q(1)] * n]
    for row, y, e in zip(A, ys, eps):
        rows.extend([[a - y - e for a in row], [y - a - e for a in row]])
    rhs = [Q(1)] + [Q(0)] * (2 * len(xs))
    proof = {key: list(map(str, values)) for key, values in
             dict(samples=xs, readings=ys, noise=eps).items()}
    proof.update(modes=n, target=str(z))
    interval = []
    for name, sign in (("lower", -1), ("upper", 1)):
        p, prices = simplex(rows, rhs, [1 + sign * v for v in f])
        b = [u - v for u, v in zip(prices[1::2], prices[2::2])]
        if sum(p) == 0:
            margin = min(sum(b[j] * (A[j][i] - ys[j]) - abs(b[j]) * eps[j]
                             for j in range(len(xs))) for i in range(n))
            proof.update(status="infeasible", separator=list(map(str, b)), margin=str(margin))
            break
        interval.append(dot(f, p))
        proof[name] = dict(p=list(map(str, p)), b=list(map(str, b)))
    else:
        lo, hi = interval
        proof.update(status="feasible", interval=list(map(str, interval)),
                     midpoint=str((hi + lo) / 2), radius=str((hi - lo) / 2))
    verify(xs, z, ys, eps, n, proof)
    return proof


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", nargs="*", default=[])
    parser.add_argument("--readings", nargs="*", required=True, type=str.strip)
    parser.add_argument("--target", required=True)
    parser.add_argument("--noise", nargs="*")
    parser.add_argument("--modes", type=int)
    # Keep negative rational readings from being parsed as option names.
    argv = [" " + a if re.fullmatch(r"-[0-9]+/[0-9]+", a) else a for a in sys.argv[1:]]
    args = parser.parse_args(argv)
    try:
        proof = solve(args.samples, args.target, args.readings, args.noise, args.modes)
    except (ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))
    print(json.dumps(proof, indent=2))


if __name__ == "__main__":
    main()
