#!/usr/bin/env python3
"""Exact arithmetic audit of the Tide witnesses, using only Python's standard library.

All comparisons use integers and Fractions. The decimal display is informational.
The Lean proof never invokes this program or trusts its output.
"""

from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
import json
from math import comb, factorial
from pathlib import Path

if not __debug__:
    raise RuntimeError("Please run without -O")

HERE = Path(__file__).resolve().parent
H, W = 128, 80
N = H * W
COL = (803, 810, 822, 837, 854, 874, 894, 914)
OFFSETS = (0, 4, 4, 3, F(3, 2))


def read(name):
    return json.loads((HERE / (name + ".json")).read_text())


def display(x):
    with localcontext() as ctx:
        ctx.prec = 16
        return str(Decimal(x.numerator) / Decimal(x.denominator))


def inverse_exp(x):
    """Reciprocal of a positive Taylor lower bound on exp(x)."""
    assert x >= 0
    y = F(x) / 16
    p = sum(y**j / factorial(j) for j in range(10))
    return 1 / p**16


def toll(v, z, s):
    # floor(s * price(v/z)) + 1, evaluated homogeneously
    x, y = v * v, z * z
    return 1 + (3 * x * (10 * y + x) * s) // (4 * y * (15 * y + 4 * x))


def receipt(values, c, d, guide=0, e=0):
    """Verify a single tilted population moment in packed integer units."""
    s = c["S"]
    t = F(c["U"], c["D"])
    assert s > 0 and t > 0
    p, q = t.numerator, t.denominator
    cost = [0] * 5
    slow = 0
    assert len(values) == N
    for v in values:
        u, z = abs(v) * p, q * d
        cost[0] += toll(u, z, s)
        if guide:
            continue
        r = 2 if 4 * u <= z else 3 if 8 * u <= 3 * z else 4
        cost[1] += toll(r * u, 4 * z, s)
        for i, b in enumerate((20, 14, 9), 2):
            cost[i] += toll(u if 80 * u > b * z else 0, z, s)
        if "beta" in c:
            i = max(0, (16 * u + z - 1) // z - 1)
            slow += toll(u * (COL[i] if i < 8 else 1000), z * 1000, s)
    if guide:
        assert cost[0] == c["B"] <= 30 * s
        assert t * F(c["T"]) / guide - e >= F(1000 * c["B"], 999 * s) + F(1, 10000)
        return
    assert cost == c["B"]
    assert max(cost) <= 30 * s
    e = F(c.get("d", 19))
    threshold = t * F(c["R"]) - e - F(1, 10000)
    for gap, k in zip(OFFSETS, cost):
        assert gap + F(1000 * k, 999 * s) <= threshold
    if "beta" in c:
        assert slow == c["beta"] <= 30 * s
        assert F(c["radius"]) + F(1000 * slow, 999 * s) <= threshold
        assert inverse_exp(F(c["radius"])) <= F(c["κ"])
        assert inverse_exp(e) <= F(c["ext"])


def check_array(g, guides, lengths, A, d0, e0):
    d = g["Q"]
    assert d == N * g["J"] and d > 0 and g["d"] == d0
    a, b = g["H"], g["V"]
    assert len(a) == len(b) == H
    assert all(len(row) == W and 0 <= min(row) and max(row) < 2**32 for row in a + b)

    # Work in centred coordinates, unlike the packed nonnegative Lean arrays.
    def h(y, x):
        return a[y % H][x % W] - d

    def v(y, x):
        return b[y % H][x % W] - d

    cells = [(y, x) for x in range(W) for y in range(H)]
    for y, x in cells:
        assert h(y, x) == h(-y, x) == -h(y, 1 - x)
        assert v(y, x) == v(y, -x) == -v(1 - y, x)
        source = d * (x == y == 0) - d // N
        assert h(y, x + 1) - h(y, x) + v(y + 1, x) - v(y, x) == source
    for f, card in [(h, "hg"), (v, "vg")]:
        receipt([f(y, x) for y, x in cells], dict(g[card], d=d0), d)
    for r, l in zip(guides, lengths):
        assert 1 <= l <= W
        receipt([sum(h(y, x + i) for i in range(l)) for y, x in cells], r, d * l, l, e0)

    R, T, u, z, D, e, M, B, total = [
        F(g[i]) for i in ("R", "T", "a", "b", "D", "u", "M", "C", "F")
    ]
    q, b0 = F(g["q"]), F(g["B"])
    assert q >= b0 >= 0
    L = g["L"]
    assert L > 0 and min(R, T, u, z, D) > 0 and B >= 0
    assert D <= min(H * u, W * z) and max(L * u, L * z) <= D
    assert e * e <= (R + q) * T * (u + q - b0) * z and A * D <= 4 * (
        (R + q) * z + T * (u + q - b0) + 2 * e
    )
    assert (L - 2) * A <= 2 * min(R + q, T) and L * A <= 4 * T and L <= min(H, W)
    assert max(F(g["hg"]["R"]) - R + u, F(g["vg"]["R"]) - T + z) <= B
    assert D + (L - 1) * B <= 2 * M
    assert sorted((f["m"], f["k"]) for f in g["G"]) == [
        (i, L - i) for i in range(L + 1)
    ]
    charged = 0
    for f in g["G"]:
        m, k = f["m"], f["k"]
        c = f["pr"]
        arr = []
        for y, x in cells:
            start_vertical = sum(h(y + i, x) for i in range(m)) - sum(
                v(y + m, x + i) for i in range(k)
            )
            start_horizontal = -sum(v(y, x + i) for i in range(k)) + sum(
                h(y + i, x + k) for i in range(m)
            )
            arr.append(start_vertical + start_horizontal)
        receipt(arr, c, 2 * d * L)
        t = F(c["U"], c["D"])
        assert L * (F(c["R"]) - 1 / t) <= (R - u) * m + (T - z) * k - m * k * A / 2
        nu = 2 * t * b0 * m / L
        assert F(f["nu"]) == nu and inverse_exp(nu) <= F(f["w"])
        amount = (
            (1 if m * k == 0 else 2)
            * (328 + 543 * F(c["κ"]))
            * F(c["ext"])
            * (1 + F(f["w"]))
            / (1000 * t)
        )
        assert amount <= F(f["fee"])
        charged += F(f["fee"])
    assert N * charged <= total
    return total / D


def windows(a):
    R = F
    g = a["core"]
    S, D, z, X, profile = a["S"], a["den"], a["z"], a["X"], a["F"]
    assert 0 < z and 2 * a["m"] * S == N * z and S > 0 and D > 0
    assert len(X) == 2 and all(len(row) == 28 for row in X)
    assert len(profile) == 514 and min(profile) == profile[0] == 0
    y = [R(min(i + 1, 128, 1024 - i - 1), 128) for i in range(1024)]
    G = max(abs(sum(y[:i]) - R(7, 8) * i) for i in range(1025))
    assert G == R(791, 16)
    yy = [sum(y[r::128]) for r in range(128)]
    assert min(yy) == max(yy) == 7
    rates = []
    fee = 2 * (
        N * 4 * R(294, 1000) * inverse_exp(a["d"])
        + len(a["il"]) * H * 5 * 4 * inverse_exp(a["e"])
    )
    for key in ("Inlet", "Ocean"):
        B = g[key]
        assert len(a["il"]) == len(a["guides"][key])
        fee += check_array(B, a["guides"][key], a["il"], 1 + R(z, S), a["d"], a["e"])
        reach = []
        for r in range(W):
            d = min(r, W - r)
            pts = [(0, 0)] + [(i, R(v["T"])) for i, v in zip(a["il"], a["guides"][key])]
            reach.append(min(v + R(B["hg"]["R"]) * abs(d - i) for i, v in pts))
        rates.append((R(B["R"]), R(B["T"]), R(B["M"]), reach, R(B["q"])))
    assert fee <= F(a["fee"])
    print("Exception estimate, assigned budget", display(fee), display(F(a["fee"])))
    path = 0
    aa = []
    hi = [0] * 7
    for x in range(513):
        u = hor = ver = U = L = 0
        for knots, (h, v, w, p, q) in zip(X, rates):
            b = 0
            t = 0
            cost = 0
            for i, num in enumerate(knots):
                r = x - 16 * i
                b += num * min(W, max(r, 0))
                if 0 <= r < W:
                    t += num
                    cost += abs(num) * p[r]
            assert b >= 0 and b + t >= 0
            u += R(b + t, D)
            hor += (b * h + cost) / D
            ver += ((b + t) * v + abs(t) * w) / D
            U += b * w / D
            L += b * q / D
        f = R(profile[x], S)
        wall = 7 * (R(z, S) * path - f)
        drift = R(z, S) * u + f - R(profile[x + 1], S)
        assert wall >= 0
        principal = f + hor
        reverse = 2 * L - f + hor
        check = [
            u,
            principal,
            wall + U / 64,
            (wall + principal + U / 32) / 2,
            reverse,
            (wall + reverse + U / 32) / 2,
            ver + 8 * G * abs(drift),
        ]
        assert max(check) <= 1, (x, list(map(float, check)))
        hi = list(map(max, hi, check))
        if x < 512:
            path += u
            aa.append(u)
    xx = [sum(aa[((r + 432) % W) :: W]) for r in range(W)]
    w = [2 * b * c for b in yy for c in xx]
    c = w[1] - w[0]
    assert (
        min(w) > 0 and c > 0 and all(t == w[0] + (i % W) * c for i, t in enumerate(w))
    )
    v = sum(w) / N
    y = sorted(w)[: N - a["k"]]
    u = sum(y) / len(y)
    assert sum((t - v) ** 2 for t in w) == R(N * (80**2 - 1), 12) * c * c
    energy = sum((R(3, 1400) * (t - v) / c) ** 2 for t in w) / 8
    assert energy <= R(314496, 100000)
    d = R(41, 5) - energy / R(999, 1000) - R(1, 10**4)
    assert inverse_exp(d) <= R(13, 2000)
    print("Seven capacity checks", *(f"{float(x):.10f}" for x in hi))
    print("Coefficient range", float(min(w)), float(max(w)))
    print("Full mean, trimmed mean, increment", float(v), float(u), float(c))
    return v, u, c


R = F


@lru_cache(maxsize=None)
def choose(n, k):
    return comb(n, k)


def exam(a, v, u, c):
    k, m, l = a["k"], a["m"], a["width"]
    q = 5120 - m
    j = (k + 1 - l) // 2
    assert 0 <= j and j + l <= k <= q and q + 2 * m + k <= N
    b = [(x, q + x, t * choose(N, q + x)) for x, t in a["prior"]]
    assert all(0 <= x <= 2 * m and t >= 0 for x, p, t in b)
    delta = R(a["fee"])
    total = sum(t for x, p, t in b)
    mean = R(sum(t * abs(x - m) for x, p, t in b), total)
    J = 3360 * c
    upper = 512 + (v * (m + mean) + 2 * J - 512) * delta + R(91, 15) * c
    raw = 0
    for i in range(j, j + l):
        weights = [(x, t * choose(p, i) * choose(N - p, k - i)) for x, p, t in b]
        raw += min(sum(t * abs(x - y) for x, t in weights) for y, p, s in b)
    lower = u * R(raw, total * choose(N, k))
    print("Top target, clipping threshold", float(m * v), float(m * v + J))
    print("Prior rows and retained count interval", len(b), j, j + l - 1)
    print(
        "Upper / lower / strict gap",
        *(f"{float(t):.12f}" for t in (upper, lower, lower - upper)),
    )
    threshold = R(a.get("error", "512"))
    assert (
        512 <= threshold <= v * m + J
        and upper + (1 - delta) * (threshold - 512) < lower
    )
    print("Excluded tolerance", float(threshold))
    print("Necessary queries", k + 1)


if __name__ == "__main__":
    import sys

    a = read(sys.argv[1] if len(sys.argv) > 1 else "tide")
    exam(a, *windows(a))
