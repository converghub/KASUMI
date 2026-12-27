"""Sharp fixed-order comparisons on explicit nondegenerate rational gauges.

The exact comparisons with the limiting constant use integer squares. This
script imports only the independent rational checks from check_hybrid.py.
"""
import argparse
from collections import Counter
import csv
from fractions import Fraction as F
import json
from math import factorial, isqrt, prod
from pathlib import Path
import subprocess
import sys

from check_hybrid import ROOT, ONE, ZERO, case_record, check, clocks, exp_negative, report_line


def less_than_cap(x):
    """Return x < 16/(17*(33+12*sqrt(7))) with rational comparisons."""
    if x <= 0:
        return True
    y = 16-17*33*x
    return y > 0 and y*y > 7*(17*12*x)**2


def verify_constants():
    # The first entry is |d_n| at the first order in each range.
    # Test both sides of each reciprocal and the full six-decimal
    # rounding interval for the last line of Table 4, using integers.
    for d, floor, rounded in [(F(2,3), 103, 103193744),
                              (F(16,14175), 60948, 60948804946)]:
        assert less_than_cap(1/((floor+1)*d))
        assert not less_than_cap(1/(floor*d))
        assert less_than_cap(1/(F(2*rounded+1,2000000)*d))
        assert not less_than_cap(1/(F(2*rounded-1,2000000)*d))


def full_window(l, v, weights, n):
    l, v = F(l), F(v)
    tau = (l-1)/(16*(3*l+1))
    steps = tuple(tau*k/sum(weights) for k in weights)
    return case_record(l, v, [(l,v)], l, v, steps, n)


def compositions(k):
    if not k:
        yield ()
    else:
        for j in range(1, k+1):
            for rest in compositions(k-j):
                yield (j, *rest)


def cases():
    for k in (1,2,4,6,8,12,16,20,24):
        Q = 10**k
        # Upper rational neighbors of 1+2*sqrt(7)/3, with width 1/Q.
        p = isqrt(28*Q*Q)//3
        assert (3*p)**2 < 28*Q*Q < (3*(p+1))**2
        l = ONE + F(p+1, Q)
        v = l+F(1,Q)
        for n in (1,2,3,4,8,10):
            yield f"band_{k}_{n}", k, full_window(l, v, (1,), n)
    # Every ordered positive composition of 6, with inert zeros inserted.
    for j, a in enumerate(compositions(6)):
        weights = (0, *a, 0)
        for n in (1,2,3,8):
            yield f"grid_{j}_{n}", 0, full_window(2, 4, weights, n)


def verify(case, k, rec, reply, stats):
    label, *fields = reply.split()
    assert label == case and fields[0] == "fixed"
    check(rec, fields, case, True, Counter())
    n = int(fields[1])
    vals = list(map(F, fields[3:]))
    pressure, load, width, bound = vals[2], vals[3], vals[4], vals[6]
    baseline, old_bound = vals[17:19]
    assert F(n) == rec[-1] and n >= 1
    assert rec[0] < rec[1] and len(rec[2]) == 1
    assert pressure == load > 0
    assert bound-pressure == width > 0 and old_bound-pressure == baseline > 0
    X, scale = clocks(rec)
    s, m = sum(X, ZERO), max(X)
    positive = sum(x > 0 for x in X)
    assert 0 < m <= s < F(1,68)
    d = F(n*2**(n+1), factorial(n+2))
    quotient = width/baseline
    assert (bound-pressure)/(old_bound-pressure) == quotient
    assert (quotient == s*d) == (positive == 1)
    assert less_than_cap(quotient/d)
    # The analytic gap term enforces strictness on every split grid.
    power = sum(x**(n+1) for x in X)
    gap = 2*baseline/scale
    penalty = (s-m)*d*(gap-m*power)
    assert 2*width/scale + penalty <= s*d*gap
    assert (penalty > 0) == (positive > 1)
    assert 103*quotient < 1
    if n >= 8:
        assert 60948*quotient < 1
        stats["order_at_least_eight"] += 1
    # Substitution at zero would return the lower product twice.
    low, _ = exp_negative(2*s,n)
    zero = prod(((1-x)/(1+x) for x in X),start=ONE)
    assert zero < low
    stats["order_zero_failure"] += 1
    if k:
        assert len(X) == 1
        assert not less_than_cap(s+F(2,10**k))
        if n == 1 and k == 24:
            assert quotient > F(1,104)
        if n == 8 and k == 24:
            assert quotient > F(1,60949)
        stats["approach"] += 1
    else:
        stats["composition"] += 1
        if positive == 2 and s == 2*m and n == 2:
            assert quotient > m*d
            stats["two_equal_exception"] += 1
        if quotient > m*d:
            assert n == 2
            stats["above_local"] += 1
    stats["equal" if positive == 1 else "strict"] += 1
    return [label, n, positive, rec[0], rec[1], s, m, quotient, "equal" if positive == 1 else "strict"]


def main():
    if not __debug__:
        raise RuntimeError("Do not disable assertions when checking sharpness")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--lean", nargs="+", default=[sys.executable, str(ROOT/"run.py"), "hybrid"])
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    inputs = list(cases())
    verify_constants()
    assert len(inputs) == 182 and len(set(name for name, _, _ in inputs)) == len(inputs)
    raw = "".join(name+" order "+report_line(rec)+"\n" for name, _, rec in inputs)
    (args.out/"cases.in").write_text(raw)
    p = subprocess.run(args.lean, input=raw, text=True, capture_output=True)
    (args.out/"cases.out").write_text(p.stdout)
    (args.out/"stderr.log").write_text(p.stderr)
    p.check_returncode()
    assert not p.stderr, p.stderr
    replies = p.stdout.splitlines()
    assert len(replies) == len(inputs)
    stats = Counter(total=len(inputs))
    rows = []
    for (label, k, rec), reply in zip(inputs, replies):
        try:
            rows.append(verify(label,k,rec,reply,stats))
        except AssertionError as exc:
            raise AssertionError(f"{label} failed sharpness check") from exc
    assert stats == Counter(total=182, approach=54, composition=128,
                            equal=58, strict=124, order_zero_failure=182,
                            above_local=31, order_at_least_eight=50, two_equal_exception=1)
    # Compare ordinary rows of Table 4 directly with rounded rational gains.
    gains = {label: round(10**6/ratio)
             for label, _, _, _, _, _, _, ratio, _ in rows}
    for k, low, high in [(1,105701042,62429677734), (2,103445540,61097522213),
                         (4,103196262,60950292527), (6,103193769,60948819822)]:
        assert (gains[f"band_{k}_1"], gains[f"band_{k}_8"]) == (low, high)
    with (args.out/"sharp.csv").open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["id","order","positive_steps","lower","upper","total","mesh",
                    "width_ratio","sharp_at_total"])
        w.writerows(rows)
    summary = json.dumps(stats, sort_keys=True, indent=2)+"\n"
    (args.out/"sharp.json").write_text(summary)
    print(summary, end="")


if __name__ == "__main__":
    main()
