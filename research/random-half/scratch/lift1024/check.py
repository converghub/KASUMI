"""Independent exact replay of the drift profile.

Computes a convex piecewise-linear loss at every possible breakpoint.
Uses direct binomial probabilities instead of the Lean recurrence.
"""

import json
import sys
from fractions import Fraction as F
from math import ceil, floor, lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "deep-floor"))
from check_tide import choose, display, inverse_exp, read, windows

if not __debug__:
    raise RuntimeError("Run without -O")


def price(a, x):
    drift = F(x - 43, 43)
    S = 10**18
    base = 2 * (
        10240 * 4 * F(294, 1000) * F(11205687, 2 * 10**15)
        + 26 * 128 * 5 * 4 * F(2061181, 10**15)
    )
    assert inverse_exp(19) <= F(11205687, 2 * 10**15)
    assert inverse_exp(20) <= F(2061181, 10**15)
    total = F(ceil(base * 35 * S), 35 * S)
    for name, D in [("Inlet", 7), ("Ocean", 5)]:
        g = a["core"][name]
        for row in g["G"]:
            d = row["pr"]
            t, m, k = F(d["U"], d["D"]), row["m"], row["k"]
            C = (
                (1 if m * k == 0 else 2)
                * (328 + 543 * F(d["κ"]))
                * F(d["ext"])
                / (1000 * t)
            )
            for sign in [1, -1]:
                y = t * F(m, m + k) * F(g["B"]) * (1 - sign * drift) / 32
                b = 1 + y + y * y / 2 + y**3 / 6
                total += F(10240, D * S) * (1 + floor(ceil(C * S) / b**32))
    return total


def check():
    a = read("tide")
    a.update(json.loads((HERE / "witness.json").read_text()))
    v, u, c = windows(a)
    k, m, l = a["k"], a["m"], a["width"]
    q, N = 5120 - m, 10240
    n = N - k
    j = (k + 1 - l) // 2
    assert 0 <= j and j + l <= k <= q and q + 2 * m + k <= N
    assert (k, m, q, j, l) == (3725, 43, 5077, 1722, 282)
    assert len(a["prior"]) == len(dict(a["prior"])) == 55
    b = [(x, q + x, t * choose(N, q + x)) for x, t in a["prior"]]
    assert all(0 <= x <= 2 * m and t > 0 for x, p, t in b)
    delta = F(a["fee"])
    mass = sum(t for x, p, t in b)
    mean = F(sum(t * abs(x - m) for x, p, t in b), mass)
    J = 3360 * c
    eps = F(a["error"])
    old = eps + (v * (m + mean) + 2 * J - eps) * delta + F(91, 15) * c
    rates = [price(a, x) for x in range(87)]
    assert rates == rates[::-1] and 0 < min(rates) <= max(rates) < F(71, 10000)
    print("Center and endpoint", display(rates[43]), display(rates[0]))

    def limit(tol):
        return (
            tol
            + F(91, 15) * c
            + sum(t * (v * (m + abs(x - m)) + 2 * J - tol) * rates[x] for x, p, t in b)
            / mass
        )

    upper = limit(512)
    assert n >= 6500
    lim = max(
        sum(max(0, 625 - max(r - i, i - r - 1, 0) ** 2) for i in range(1, 81))
        for r in range(81)
    )
    assert lim <= 21450
    assert F(269) ** 2 <= F(11, 200) * (625 * n - 128 * lim)
    rho = 269 * c
    assert 0 < 2 * rho < u
    scale = lcm(u.denominator, rho.denominator)
    A = int(u * scale)
    B = int(rho * scale)
    points = [A * x for x, p, t in b]
    losses = [
        [max(B, abs(y - z)) for y in points] for x in points for z in [x - B, x + B]
    ]
    plain = [[abs(y - x) for y in points] for x in points]
    raw = 0
    simple = 0
    for i in range(j, j + l):
        assert all(47 * n <= 100 * (p - i) <= 53 * n for x, p, t in b)
        w = [t * choose(p, i) * choose(N - p, k - i) for x, p, t in b]
        raw += min(sum(x * y for x, y in zip(row, w)) for row in losses)
        simple += min(sum(x * y for x, y in zip(row, w)) for row in plain)
    base = F(simple, scale * mass * choose(N, k))
    lower = F(raw, scale * mass * choose(N, k))
    assert eps == F(25601, 50)
    assert 512 <= eps <= m * v + J
    final = limit(eps)
    assert base <= upper < final < lower < old
    print("Uniform estimate", display(old))
    print("Profile estimate at excluded tolerance", display(final))
    print("Gain from profile at fixed prior", display(old - final))
    print("Mean absolute deviation guarantee", display(rho))
    print("Prior rows and retained count interval", len(b), j, j + l - 1)
    print(
        "Unrefined lower, gain, final lower",
        *(display(t) for t in (base, lower - base, lower)),
    )
    print("Upper at 512, strict gap", display(upper), display(lower - upper))
    print("Excluded tolerance, residual gap", display(eps), display(lower - final))
    print("Necessary queries", k + 1)


if __name__ == "__main__":
    check()
