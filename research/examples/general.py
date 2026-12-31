"""Exact recovery with a measured total and selected nonnegative components.

Run python3 general.py --demo or send one JSON object on stdin, e.g.
{"op":"reconstruct","lo":[0,-1],"hi":[2,1],"total":1,"guard":[true,false],"delta":"1/4"}
{"op":"budget","r":[1,1],"b":[1,1],"guard":[true,false],"delta":"1/4"}
{"op":"uniform","r":1,"guard":[true,false],"delta":"1/4"}
{"op":"exchange","weights":[1,0,1,0],"r":[4,2,3,1]}

Each True guard enforces nonnegativity on both truth and estimate. Estimates
sum to the reported total T. An all-True guard precludes a negative T.
The true sum may differ by at most delta. Arrays use zero-based indexing.
Exchange bounds a weighted combination of conservative exchange errors.
Use integers, Fraction objects or exact decimal/fraction strings. Rational
JSON results are strings. Input bounds must already be justified externally.
"""
import argparse
import json
import re
import sys
from fractions import Fraction as Q
from itertools import groupby


def _number(x):
    if type(x) in (int, Q):
        return Q(x)
    if type(x) is str and re.fullmatch(r"[+-]?[0-9]+(?:/[0-9]+|\.[0-9]+)?", x):
        try:
            return Q(x)
        except ZeroDivisionError as exc:
            raise ValueError("zero denominator") from exc
    raise ValueError("expected an integer or an exact decimal or fraction string")


def _nonnegative(x):
    q = _number(x)
    if q < 0:
        raise ValueError("radii, tolerances and total uncertainty must be nonnegative")
    return q


def _indices(guard):
    if (type(guard) not in (list, tuple) or any(type(x) is not bool for x in guard)
            or not guard):
        raise ValueError("guard must be a nonempty boolean array")
    return range(len(guard))


def _vector(data, indices, parse=_number):
    if type(data) not in (list, tuple) or len(data) != len(indices):
        raise ValueError("expected an array matching guard")
    return list(map(parse, data))


def exchange(weights, r):
    """Sharp bound for sum(weights[i] * error[i]) with sum(error) = 0.

    The positive extreme witness is an error vector. Negate it for the
    negative extreme. Bounds on each absolute error are supplied in r.
    """
    if (type(weights) not in (list, tuple) or type(r) not in (list, tuple)
            or len(weights) != len(r)):
        raise ValueError("expected weights and r arrays of equal length")
    w, widths = list(map(_number, weights)), list(map(_nonnegative, r))
    total = sum(widths, Q())
    # At the first crossing of half the mass, neither strict side has
    # more mass than the other side and the ties combined.
    median, running = Q(), Q()
    for i in sorted(range(len(w)), key=w.__getitem__):
        running += widths[i]
        if 2 * running >= total:
            median = w[i]
            break
    below = sum((b for x, b in zip(w, widths) if x < median), Q())
    above = sum((b for x, b in zip(w, widths) if x > median), Q())
    ties = total - below - above
    share = (below - above) / ties if ties else Q()
    witness = [(-b if x < median else b if x > median else b * share)
               for x, b in zip(w, widths)]
    bound = sum((abs(x - median) * b for x, b in zip(w, widths)), Q())
    return dict(median=median, bound=bound, witness=witness)


def uniform_bound(r, guard, delta=0):
    """Sharp uniform tolerance for diameter 2r, or None if no bound works."""
    n = len(_indices(guard))
    m = guard.count(False)
    r, delta = _nonnegative(r), _nonnegative(delta)
    if not m and delta:
        return None  # A negative total is possible even for the zero truth.
    return max((delta + 2 * (k - 1) * r) / k for k in (max(1, m), n))


def budget(r, b, guard, delta=0):
    """Test tolerances b for every compatible fibre of component diameters ≤ 2r.

    Failure returns a sign, coordinate or subset obstruction and a
    counterexample total T. With that total and the same delta, the
    box 0 <= x_i <= 2r_i admits no estimate within b for the entire slab.
    The sorted scan uses O(n log n) comparisons and O(n) arithmetic operations.
    """
    indices = _indices(guard)
    r = _vector(r, indices, _nonnegative)
    b = _vector(b, indices, _nonnegative)
    delta = _nonnegative(delta)
    if all(guard) and delta:
        return dict(feasible=False, kind="negative_total", counterexample_total=-delta)
    radius = sum(r)
    for i in indices:
        need = min(r[i], radius - r[i] + delta)
        if b[i] < need:
            # Two admissible truths attain 0 and 2*need on i. Their sums
            # are 2*min(need, sum of other radii) and 2*need respectively.
            return dict(feasible=False, kind="coordinate", index=i, need=need, have=b[i],
                        counterexample_total=need + min(need, radius - r[i]))

    # At each threshold t >= max_J r, the worst set is J plus all guarded
    # positive contributions with r_i <= t. Process equal thresholds together.
    active = [i for i in indices if not guard[i]]
    floor = max((r[i] for i in active), default=Q(0))
    extra = sorted((max(floor, r[i]), i) for i in indices if guard[i] and 2 * r[i] > b[i])
    lower = delta + 2 * sum(r[i] for i in active)
    have = sum(b[i] for i in active)
    for t, group in groupby([(floor, None)] + extra, key=lambda item: item[0]):
        for _, i in group:
            if i is not None:
                active.append(i)
                lower += 2 * r[i]
                have += b[i]
        if have < lower - 2 * t:
            return dict(feasible=False, kind="subset", indices=sorted(active),
                        need=lower - 2 * t, have=have, counterexample_total=2 * t - delta)
    return dict(feasible=True)


def _box(lo, hi, total, guard, delta):
    indices = _indices(guard)
    lo, hi = _vector(lo, indices), _vector(hi, indices)
    total, delta = _number(total), _nonnegative(delta)
    for i in indices:
        if guard[i]:
            lo[i] = max(lo[i], Q(0))
        if lo[i] > hi[i]:
            raise ValueError(f"inconsistent bounds or sign at index {i}")
    a, z = sum(lo), sum(hi)
    if a > total + delta or z < total - delta:
        raise ValueError("box is inconsistent with the measured total")
    low = [max(lo[i], total - delta - z + hi[i]) for i in indices]
    high = [min(hi[i], total + delta - a + lo[i]) for i in indices]
    return indices, total, low, high


def _fit(low, high, total):
    """Interpolate the two corners as in GeneralRecovery.fit_sum."""
    a, z = sum(low), sum(high)
    if a == z:
        return low
    weight = (total - a) / (z - a)
    return [x + weight * (y - x) for x, y in zip(low, high)]


def endpoint(lo, hi, total, guard, index, side, delta=0):
    """Realize one marginal extreme as a compatible vector, for checking bounds."""
    indices, total, low, high = _box(lo, hi, total, guard, delta)
    if type(index) is not int or index not in indices or side not in ("low", "high"):
        raise ValueError("expected a valid index and side 'low' or 'high'")
    low[index] = high[index] = (low if side == "low" else high)[index]
    return _fit(low, high, max(sum(low), min(total, sum(high))))


def _sharp(indices, low, high, total, guard):
    """Find the binding inequality for the smallest common tolerance."""
    i = max(indices, key=lambda j: high[j] - low[j])
    best = (high[i] - low[i]) / 2
    binding = dict(kind="coordinate", index=i)
    upper = (total - sum(low)) / len(indices)
    if upper > best:
        best, binding = upper, dict(kind="upper_sum")

    # sum max(0, high_i - b) on guarded entries gives one lower-sum
    # condition per superset of the signed indices. For each size, only
    # the largest guarded high_i matter. Store a count to avoid prefix copies.
    signed = [i for i in indices if not guard[i]]
    extra = sorted((i for i in indices if guard[i]), key=high.__getitem__, reverse=True)
    gap = sum(high[i] for i in signed) - total
    count = None
    for k in range(len(extra) + 1):
        if k:
            gap += high[extra[k - 1]]
        if not signed and not k:
            continue  # T >= 0 already checked for the empty subset.
        need = gap / (len(signed) + k)
        if need > best:
            best, count = need, k
    if count is not None:
        binding = dict(kind="lower_sum", indices=sorted(signed + extra[:count]))
    return best, binding


def reconstruct(lo, hi, total, guard, delta=0, b=None):
    """Recover from a box intersected with the signs and measured total slab.

    Without b, use the sharp common tolerance. 'binding' certifies this lower
    bound via marginal endpoints. With b, test these individual tolerances.
    The returned center need only respect the signs, reported total and error
    budget. Membership of the center in the input box is not required.
    """
    indices, total, low, high = _box(lo, hi, total, guard, delta)
    if b is not None:
        b = _vector(b, indices, _nonnegative)
    if all(guard) and total < 0:
        return dict(low=low, high=high, feasible=False,
                    failure=dict(kind="negative_total", minimum=Q(0), total=total))
    sharp, binding = _sharp(indices, low, high, total, guard)
    if b is None:
        b = [sharp] * len(indices)
    result = dict(low=low, high=high, sharp=sharp, binding=binding, b=b, feasible=False)
    lower = [max(Q(0), high[i] - b[i]) if guard[i] else high[i] - b[i] for i in indices]
    upper = [low[i] + b[i] for i in indices]
    for i in indices:
        if lower[i] > upper[i]:
            return dict(result, failure=dict(kind="coordinate", index=i,
                                             need=(high[i] - low[i]) / 2, have=b[i]))
    if sum(lower) > total:
        return dict(result, failure=dict(kind="lower_sum", minimum=sum(lower), total=total))
    if sum(upper) < total:
        return dict(result, failure=dict(kind="upper_sum", maximum=sum(upper), total=total))
    center = _fit(lower, upper, total)
    worst = [max(high[i] - center[i], center[i] - low[i]) for i in indices]
    return dict(result, feasible=True, center=center, worst=worst)


def _unique(pairs):
    obj = {}
    for k, v in pairs:
        if k in obj:
            raise ValueError(f"duplicate key {k!r}")
        obj[k] = v
    return obj


def _request():
    req = json.load(sys.stdin, object_pairs_hook=_unique)
    if type(req) is not dict:
        raise ValueError("expected one JSON object")
    op = req.pop("op", None)
    if op == "exchange":
        return exchange(**req)
    if op == "uniform":
        return {"bound": uniform_bound(**req)}
    if op == "budget":
        return budget(**req)
    if op == "reconstruct" and req.get("b", True) is not None:
        return reconstruct(**req)
    if op == "endpoint":
        return {"point": endpoint(**req)}
    raise ValueError("expected op budget, exchange, uniform, reconstruct or endpoint and no null values")


def demo():
    """Synthetic eight-component reading, in the order of GeneralHeat.eight."""
    guard = [True] * 5 + [False] * 3
    report = dict(lo=[1, 0, 0, 0, 0, -1, -1, -1], hi=[3, 2, 2, 2, 2, 1, 1, 1],
                  total=1, delta="1/2", guard=guard)
    bound = uniform_bound(1, guard, report["delta"])
    return dict(channels=["shock", "drag", "fluid", "solid", "slip", "space", "time", "solver"],
                report=report, universal=bound, result=reconstruct(**report))


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--demo", action="store_true", help="print a synthetic 5+3 example")
    args = parser.parse_args()
    try:
        result = demo() if args.demo else _request()
        print(json.dumps(result, default=str, indent=2))
    except (ValueError, TypeError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
