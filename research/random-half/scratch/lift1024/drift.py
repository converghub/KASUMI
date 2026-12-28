"""Exact fixed-point constants for the two-sided exponential bounds."""

import json
import sys
from fractions import Fraction as F
from math import ceil, lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / "deep-floor"
sys.path.insert(0, str(OLD))
import emit_tide as tide

data = json.loads((OLD / "tide.json").read_text())
tide.z = F(data["z"], data["S"])
denom = 2150000000
unit = 10**18
den_bill = 35 * unit
raw_base = ceil(
    den_bill
    * 2
    * (
        10240 * 4 * F(294, 1000) * F(11205687, 2000000000000000)
        + 26 * 128 * 5 * 4 * F(2061181, 1000000000000000)
    )
)


def rays(name):
    g = data["core"][name]
    for j in g["G"]:
        m, k, d = j["m"], j["k"], j["pr"]
        t = F(d["U"], d["D"])
        factor = (328 + 543 * F(d["κ"])) / 1000
        mult = 1 if m * k == 0 else 2
        a = denom * t * m * F(g["B"]) / ((m + k) * 43)
        assert a.denominator == 1
        yield ceil(unit * mult / t * factor * F(d["ext"])), int(a)


def discounted(c, y):
    b = 32 * denom
    n = 6 * b**3 + 6 * y * b**2 + 3 * y**2 * b + y**3
    return c * (6 * b**3) ** 32 // n**32 + 1


def subtotal(name, x):
    return sum(
        discounted(c, a * (86 - x)) + discounted(c, a * x) for c, a in rays(name)
    )


def fee_at(x):
    return F(
        raw_base + 10240 * (5 * subtotal("Inlet", x) + 7 * subtotal("Ocean", x)),
        den_bill,
    )


def coefficients(v):
    m, _, _, _, _, c, mean, u, J, L, _, eps, *_ = tide.stats(v)
    terms = [eps + L, (m * mean + 2 * J - eps) / den_bill, mean / den_bill, u, 269 * c]
    scale = lcm(*(s.denominator for s in terms))
    return [scale] + [int(s * scale) for s in terms]
