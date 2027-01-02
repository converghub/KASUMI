"""Rational replay of Lean field bounds against 112-bit interval records."""

import math
import re
from fractions import Fraction as Q

UNIT = 2**112
GRID = 32


def read_polynomial(source, name, degree):
    # Accept only a literal expansion with the exponents in order.
    header = f"def {name} (u : ℝ) :="
    chunks = source.split(header)
    if len(chunks) != 2 or not chunks[0].endswith("\n"):
        raise ValueError(f"ambiguous or missing polynomial {name}")
    body, end, rest = chunks[1].partition("\n\n")
    terms = body.split("+")
    if not end or not rest.startswith(f"def {name}v (") or len(terms) != degree + 1:
        raise ValueError(f"unexpected definition of {name}")
    result = []
    for i, term in enumerate(terms):
        power = rf"\*u\^{i}" if i else ""
        m = re.fullmatch(r"\((-?[0-9]+)/([1-9][0-9]*)\)" + power, term.strip())
        if not m:
            raise ValueError(f"unexpected term in {name} at power {i}")
        result.append(Q(int(m[1]), int(m[2])))
    return result


def barriers(polys, h):
    def value(poly):
        y = Q(0)
        for c in reversed(poly):
            y = c + h * y
        return y

    xl, xu, sl, su = map(value, polys)
    if not (0 <= h <= 1 and 0 < xl < xu and 0 < sl < su):
        raise ValueError("invalid polynomial enclosure")
    return xl, xu, sl, su


def field_box(polys, h, fields):
    xl, xu, sl, su = barriers(polys, h)
    a = fields(xl, sl, 1 - h)
    b = fields(xu, su, 1 - h)
    return {k: (min(a[k], b[k]), max(a[k], b[k])) for k in a}


def check(name, item, bounds):
    """Test intersection separately. The reported error uses only box_two."""
    a, b = bounds
    if (
        set(item) != {"lo", "hi", "rk", "error"}
        or any(type(item[k]) is not int for k in ("lo", "hi", "error"))
        or type(item["rk"]) is not float
        or not math.isfinite(item["rk"])
    ):
        raise ValueError(f"invalid measurement {name}")
    lo, hi = Q(item["lo"], UNIT), Q(item["hi"], UNIT)
    if max(a, lo) > min(b, hi):
        raise ValueError(f"disjoint enclosures for {name}")
    v = Q(item["rk"])
    if math.ceil(UNIT * max(v - lo, hi - v)) != item["error"]:
        raise ValueError(f"inconsistent error ceiling for {name}")
    return max(v - a, b - v)


def ceiling(x):
    # Integer units of 10^-16, rounded upwards only at the output boundary.
    return math.ceil(10**16 * x)


def sample_errors(samples, field_bounds, polys):
    if len(samples) != GRID + 1:
        raise ValueError("unexpected grid size")
    errors = {}
    for i, row in enumerate(samples):
        fields = field_bounds(polys, Q(i, GRID))
        if row.keys() != fields.keys():
            raise ValueError("unexpected sample fields")
        for k, bounds in fields.items():
            err = check(f"{i}/{k}", row[k], bounds)
            errors[k] = max(errors.get(k, 0), ceiling(err))
    return errors, fields
