"""Compare both representations of every exceptional charge and the fixed scales."""

import json
from fractions import Fraction as F

from check import price
from drift import HERE, coefficients, data, den_bill, fee_at, raw_base, tide


def test_all():
    assert raw_base == 14326409542860800
    assert den_bill == 35 * 10**18
    for x in range(87):
        assert price(data, x) == fee_at(x), x
    v = {**data, **json.loads((HERE / "witness.json").read_text())}
    scale, A, B, C, U, Z = coefficients(v)
    assert scale == 3648400000000000000000000000000000
    _, _, _, _, _, c, mean, u, J, L, _, eps, *_ = tide.stats(v)
    assert (scale * u, scale * 269 * c) == (U, Z)
    for x in range(87):
        w = fee_at(x) * den_bill
        assert w.denominator == 1
        lhs = A + (B + C * abs(x - 43)) * w
        rhs = scale * (
            eps + (mean * (43 + abs(x - 43)) + 2 * J - eps) * price(data, x) + L
        )
        assert lhs == rhs
    assert fee_at(43) < F(data["fee"]) < fee_at(0)
    print("All 87 rate pairs and scaled costs agree")


if __name__ == "__main__":
    test_all()
