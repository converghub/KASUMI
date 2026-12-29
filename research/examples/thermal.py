"""Exact forecast certificates for rates (i+1)/2, i = 0,...,n-1.

Samples and target are rational exp(-time) values in (0,1]. Noise bounds
are absolute errors in cumulative heat for unit initial modal energy.
The interval is conditional on the displayed worst-case common reading y.
The affine rule a + b.y has the stated radius for all admissible readings.

For small examples only. At most 12 modes, 8 samples, 32-bit input fractions
and 4096 simplex pivots. A resource limit raises an error without a forecast.
"""
import argparse
from fractions import Fraction as Q
import json
from math import prod
import re


def rational(value):
    if type(value) is str:
        if not re.fullmatch(r"[+-]?[0-9]{1,10}([/.][0-9]{1,10})?", value):
            raise ValueError("use small integers, decimals or fractions")
        try:
            value = Q(value)
        except ZeroDivisionError as exc:
            raise ValueError("zero denominator") from exc
    if type(value) not in (int, Q) or max(value.numerator.bit_length(),
                                          value.denominator.bit_length()) > 32:
        raise ValueError("expected an exact input with 32-bit numerator and denominator")
    return Q(value)


def problem(samples, target, noise, modes):
    if not isinstance(samples, (list, tuple)):
        raise ValueError("supply an array of sample coordinates")
    if noise is not None and not isinstance(noise, (list, tuple)):
        raise ValueError("supply an array of error bounds")
    m = len(samples)
    n = m + 2 if modes is None else modes
    if type(n) is not int or not 1 <= n <= 12 or m > 8:
        raise ValueError("expected 1 to 12 modes and at most 8 samples")
    if noise is not None and len(noise) != m:
        raise ValueError("supply one noise bound per sample")
    xs = [rational(x) for x in samples]
    z = rational(target)
    eps = [Q(0)] * m if noise is None else [rational(e) for e in noise]
    if not all(0 < x <= 1 for x in xs + [z]):
        raise ValueError("exp(-time) must lie in (0,1]")
    if any(e < 0 for e in eps):
        raise ValueError("supply one nonnegative noise bound per sample")
    return xs, z, eps, n


def dot(u, v):
    return sum((x * y for x, y in zip(u, v)), Q(0))


def response(x, n):
    return [1 - x**i for i in range(1, n + 1)]


def grid(xs, z):
    """Interpolate g(X) = sum p_i X^i at 1, -1 and the samples.

    The available data give g(1) = 1 and g(x_j) = (1-y_j)/x_j. Omitting
    g(-1) costs exactly z |L_{-1}(z)|, since its magnitude is at most one
    and the alternating coefficient construction attains both signs.
    """
    nodes = [Q(1), Q(-1)] + xs

    def weight(x):
        return prod((z - t) / (x - t) for t in nodes if t != x)

    b = [z * weight(x) / x for x in xs]
    a = 1 - z * weight(Q(1)) - sum(b)
    d = [Q(1), Q(-1)]
    for x in xs:
        d = [(x * u - v) / (1 + x) for u, v in zip(d + [0], [0] + d)]
    if weight(Q(-1)) > 0:
        d = [-v for v in d]
    return [max(v, Q(0)) for v in d], [max(-v, Q(0)) for v in d], a, b


def simplex(rows, rhs, c):
    """Maximize c.x with rows x <= rhs and x >= 0, starting at x=0.

    The last row stores the objective with negated reduced costs. At
    optimality its slack columns give the nonnegative dual multipliers.
    """
    n, m = len(c), len(rhs)
    basis = list(range(n, n + m))
    table = [row + [Q(i == j) for j in range(m)] + [rhs[i]]
             for i, row in enumerate(rows)]
    table.append([-v for v in c] + [Q(0)] * (m + 1))
    for count in range(4097):
        # Bland's rule for entering and leaving variables, including ties.
        col = next((j for j, v in enumerate(table[-1][:-1]) if v < 0), None)
        if col is None:
            x = [Q(0)] * (n + m)
            for i, j in enumerate(basis):
                x[j] = table[i][-1]
            return x[:n], table[-1][n:-1]
        if count == 4096:
            raise ValueError("simplex pivot budget exhausted")
        _, _, i = min((row[-1] / row[col], basis[k], k)
                      for k, row in enumerate(table[:-1]) if row[col] > 0)
        pivot = [v / table[i][col] for v in table[i]]
        for k, row in enumerate(table):
            if row[col]:
                table[k] = [v - row[col] * w for v, w in zip(row, pivot)]
        table[i] = pivot
        basis[i] = col


def linear_program(A, f, eps):
    """Maximize f.(p-q) subject to two probabilities and |A(p-q)| <= 2 eps.

    Eliminate the last probability of each endpoint. The two simplex
    constraints have dual prices alpha and beta. After centering at the
    last mode the residual lies in [-beta, alpha], so shift by its midpoint.
    """
    n = len(f) - 1
    zeros, ones = [Q(0)] * n, [Q(1)] * n
    rows, rhs = [ones + zeros, zeros + ones], [Q(1), Q(1)]

    def contrast(row):
        d = [v - row[-1] for v in row[:-1]]
        return d + [-v for v in d]

    for row, e in zip(A, eps):
        g = contrast(row)
        rows.extend([g, [-v for v in g]])
        rhs.extend([2 * e, 2 * e])
    x, prices = simplex(rows, rhs, contrast(f))
    p, q = x[:n], x[n:]
    alpha, beta = prices[:2]
    b = [u - v for u, v in zip(prices[2::2], prices[3::2])]
    a = f[-1] - dot(b, [row[-1] for row in A]) + (alpha - beta) / 2
    return p + [1 - sum(p, Q(0))], q + [1 - sum(q, Q(0))], a, b


def number(v):
    """Output fractions may need more digits than the input coordinates."""
    if type(v) is not str or not re.fullmatch(r"-?[0-9]{1,4096}(/[1-9][0-9]{0,4095})?", v):
        raise ValueError("invalid rational in certificate")
    return Q(v)


def verify(samples, target, noise, modes, proof):
    """Check the two matching bounds directly, independent of the optimizer."""
    xs, z, eps, n = problem(samples, target, noise, modes)
    m = len(xs)

    def require(condition, label):
        if not condition:
            raise ValueError("invalid certificate: " + label)

    def vector(key, size):
        data = proof[key]
        require(type(data) is list and len(data) == size, key)
        return list(map(number, data))

    require(type(proof) is dict and set(proof) ==
            {"modes", "target", "samples", "noise", "p", "q", "y", "b", "a", "radius", "interval"},
            "fields")
    require(type(proof["modes"]) is int and proof["modes"] == n and
            proof["target"] == str(z) and vector("samples", m) == xs and
            vector("noise", m) == eps, "problem")
    p, q = vector("p", n), vector("q", n)
    y, b = vector("y", m), vector("b", m)
    a, r = number(proof["a"]), number(proof["radius"])
    f = response(z, n)
    A = [response(x, n) for x in xs]
    for u in (p, q):
        require(min(u) >= 0 and sum(u) == 1, "probability")
    for j in range(m):
        left, right = dot(A[j], q), dot(A[j], p)
        require(left + right == 2 * y[j] and abs(left - right) <= 2 * eps[j], "common reading")
    lo, hi = vector("interval", 2)
    require((lo, hi) == (dot(f, q), dot(f, p)) and hi - lo == 2 * r, "lower bound")
    cost = dot(list(map(abs, b)), eps)
    for i in range(n):
        require(abs(f[i] - a - dot(b, [row[i] for row in A])) + cost <= r, "upper bound")
    require(a + dot(b, y) == (hi + lo) / 2, "midpoint")


def solve(samples, target, noise=None, modes=None):
    xs, z, eps, n = problem(samples, target, noise, modes)
    A = [response(x, n) for x in xs]
    f = response(z, n)
    if n == len(xs) + 2 and not any(eps) and len(set(xs + [1])) == len(xs) + 1:
        p, q, a, b = grid(xs, z)
    else:
        p, q, a, b = linear_program(A, f, eps)
    y = [(dot(row, p) + dot(row, q)) / 2 for row in A]
    lo, hi = dot(f, q), dot(f, p)
    proof = {key: list(map(str, values)) for key, values in
             dict(samples=xs, noise=eps, p=p, q=q, y=y, b=b, interval=[lo, hi]).items()}
    proof.update(modes=n, target=str(z), a=str(a), radius=str((hi - lo) / 2))
    verify(xs, z, eps, n, proof)
    return proof


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", nargs="*", default=[], help="rational exp(-t_j)")
    parser.add_argument("--target", required=True, help="rational exp(-T)")
    parser.add_argument("--noise", nargs="*", help="absolute bounds, default zero")
    parser.add_argument("--modes", type=int, help="default number of samples plus two")
    args = parser.parse_args()
    try:
        proof = solve(args.samples, args.target, args.noise, args.modes)
    except (ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))
    print(json.dumps(proof, indent=2))


if __name__ == "__main__":
    main()
