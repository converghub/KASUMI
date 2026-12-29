"""Exact minimax recovery from named intervals and one exact total (WP 24).

Input: {"total": 1, "bounds": {"a": [0, 1], "b": ["-1/2", 1.5]}}.
Use integers, finite decimals without exponents or quoted fractions. The
bounds can include signed contributions. All quantities share one unit.

The error is the largest absolute component error. The independent center
is unconstrained, the sum center must reproduce the total, and the feasible
center must also stay in the box. A witness is an allocation attaining the
error in this information set. No PDE realizability is inferred.

Run python3 examples/coupled.py examples/coupled.json > report.json
and add --verify report.json to check the report without optimizing.
"""

import argparse
import json
import re
from fractions import Fraction as Q
from pathlib import Path

MODES = ("independent", "sum", "feasible")
SCOPE = "Worst component error over the supplied intervals and exact total only."


def require(test, message):
    if not test:
        raise ValueError(message)


def number(value):
    if type(value) in (int, Q):
        return Q(value)
    require(type(value) is str and re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*|\.[0-9]+)?", value),
            "expected an exact integer, decimal or fraction")
    return Q(value)


def parse(text):
    def unique(pairs):
        out = {}
        for key, value in pairs:
            require(key not in out, f"duplicate key {key!r}")
            out[key] = value
        return out

    return json.loads(text, object_pairs_hook=unique, parse_float=number, parse_constant=number)


def keys(obj, names):
    require(type(obj) is dict and obj.keys() == set(names), "missing or unexpected fields")


def projections(data):
    """Recovery.coordinate gives the attainable interval of each component."""
    keys(data, ("total", "bounds"))
    total, bounds = number(data["total"]), data["bounds"]
    require(type(bounds) is dict and bounds, "supply at least one named interval")
    lo, hi = {}, {}
    for name, interval in bounds.items():
        require(type(name) is str and name.isprintable() and name.strip() == name and name,
                "invalid component name")
        require(type(interval) is list and len(interval) == 2, f"expected [lo, hi] for {name!r}")
        lo[name], hi[name] = map(number, interval)
        require(lo[name] <= hi[name], f"reversed interval for {name!r}")
    down, up = total - sum(lo.values()), sum(hi.values()) - total
    require(min(down, up) >= 0, "incompatible total and intervals")
    return (total, {i: max(lo[i], hi[i] - up) for i in lo},
            {i: min(hi[i], lo[i] + down) for i in lo})


def fill(lo, hi, total):
    """Interpolate with one common factor as in Recovery.fill."""
    left = sum(lo.values())
    width = sum(hi.values()) - left
    alpha = (total - left) / width if width else Q(0)
    return {i: a + alpha * (hi[i] - a) for i, a in lo.items()}


def strings(vector):
    return {i: str(v) for i, v in vector.items()}


def certificate(total, low, high, center, radius, lower_bound):
    # Pin the worst endpoint. Every tight endpoint admits a completion.
    _, name, value = max((abs(center[i] - v), i, v) for i in low for v in (low[i], high[i]))
    witness = fill({**low, name: value}, {**high, name: value}, total)
    return {"center": strings(center), "radius": str(radius),
            "lower_bound": lower_bound, "witness": strings(witness)}


def solve(data):
    """O(n log n) comparisons and rational operations, with O(n) entries."""
    total, low, high = projections(data)
    width = {i: high[i] - low[i] for i in low}
    order = sorted(width, key=lambda i: (-width[i], i))
    n = len(order)
    down, up = total - sum(low.values()), sum(high.values()) - total
    half = width[order[0]] / 2
    diameter = {"kind": "diameter", "channel": order[0]}
    mid = {i: (low[i] + high[i]) / 2 for i in low}

    def report(center, r, bound):
        return certificate(total, low, high, center, r, bound)

    result = {"scope": SCOPE, "total": str(total),
              "intervals": {i: [str(low[i]), str(high[i])] for i in low},
              "independent": report(mid, half, diameter)}

    # With just a total constraint, the allowed center intervals are
    # [high_i - r, low_i + r], even for channels fixed by the input.
    r, bound = half, diameter
    if max(up, down) > n * r:
        r = max(up, down) / n
        bound = {"kind": "sum_upper" if up >= down else "sum_lower"}
    center = fill({i: high[i] - r for i in low}, {i: low[i] + r for i in low}, total)
    result["sum"] = report(center, r, bound)

    # Recovery.prefix_exact: include the whole tie at each threshold.
    capacity = min(up, down)
    r, bound = half, diameter
    prefix = Q(0)
    for count, i in enumerate(order, 1):
        prefix += width[i]
        if count == n or width[i] > width[order[count]]:
            candidate = (prefix - capacity) / count
            if candidate > r:
                r, bound = candidate, {"kind": "prefix", "channel": i}
    left = {i: max(low[i], high[i] - r) for i in low}
    right = {i: min(high[i], low[i] + r) for i in low}
    result["feasible"] = report(fill(left, right, total), r, bound)
    verify(data, result)
    return result


def check_bound(mode, bound, low, high, total, r):
    """Check a necessary inequality attaining equality, without sorting."""
    require(type(bound) is dict, "missing lower bound")
    kind = bound.get("kind")
    down, up = total - sum(low.values()), sum(high.values()) - total
    if kind in ("sum_upper", "sum_lower") and mode != "independent":
        keys(bound, ("kind",))
        require(len(low) * r == (up if kind == "sum_upper" else down), "invalid sum bound")
        return
    keys(bound, ("kind", "channel"))
    i = bound["channel"]
    require(type(i) is str and i in low, "invalid channel")
    width = high[i] - low[i]
    if kind == "diameter":
        require(2 * r == width, "invalid diameter")
        return
    require(mode == "feasible" and kind == "prefix", "invalid lower bound")
    # For any subset S, feasibility forces sum_{i in S}(width_i - r)
    # <= min(total - sum(low), sum(high) - total).
    excess = sum(high[j] - low[j] - r for j in low if high[j] - low[j] >= width)
    require(excess == min(up, down), "invalid prefix bound")


def verify(data, proof):
    """Linear certificate checks using the externally supplied input."""
    total, low, high = projections(data)
    keys(proof, ("scope", "total", "intervals", *MODES))
    require(proof["scope"] == SCOPE and proof["total"] == str(total), "wrong scope or total")
    require(proof["intervals"] == {i: [str(low[i]), str(high[i])] for i in low},
            "wrong coordinate projections")

    def read(value):
        q = number(value)
        require(str(q) == value, "expected a canonical rational string")
        return q

    def vector(values):
        keys(values, low)
        return {i: read(values[i]) for i in low}

    def inside(v):
        return all(low[i] <= v[i] <= high[i] for i in low)

    for mode in MODES:
        entry = proof[mode]
        keys(entry, ("center", "radius", "witness", "lower_bound"))
        r = read(entry["radius"])
        y, x = vector(entry["center"]), vector(entry["witness"])
        require(mode == "independent" or sum(y.values()) == total, "center violates total")
        require(mode != "feasible" or inside(y), "center violates intervals")
        require(all(high[i] - r <= y[i] <= low[i] + r for i in low), "insufficient radius")
        require(inside(x) and sum(x.values()) == total, "infeasible witness")
        require(max(abs(y[i] - x[i]) for i in low) == r, "witness misses radius")
        check_bound(mode, entry["lower_bound"], low, high, total, r)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("input", type=Path)
    parser.add_argument("--verify", type=Path, metavar="REPORT")
    args = parser.parse_args()
    try:
        data = parse(args.input.read_text(encoding="utf-8"))
        if args.verify:
            verify(data, parse(args.verify.read_text(encoding="utf-8")))
            print(json.dumps({"verified": True, "scope": SCOPE}))
        else:
            print(json.dumps(solve(data), indent=2, sort_keys=True))
    except (ValueError, OSError, RecursionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
