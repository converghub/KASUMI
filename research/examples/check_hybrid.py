"""Check the hybrid six-component certificate with exact, independent formulas.

Run from research using python3 examples/check_hybrid.py build/hybrid-cases.
All endpoints and order decisions are checked as fractions. No source or test
object from the Lean development is imported into this calculation.
"""
import argparse
from collections import Counter
import csv
from fractions import Fraction as F
from functools import lru_cache
import hashlib
from itertools import chain, product
import json
from math import factorial, prod
from pathlib import Path
from random import Random
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
ZERO, ONE = F(0), F(1)
# The first 166 input lines reproduce the positive-order-only experiment.
LEGACY = "b2aa41677d85e0b9131c6c10d7a157a3c4683adef733f06f89463d76897bc869"


@lru_cache(None)
def section(row, g):
    """Enumerate all faces, allowing the free pressure ratios to coincide.

    A stationary point of the shock response on a face has equal free
    coordinates, as its derivative is strictly increasing. Vertices have
    at most one free coordinate. This calculation needs no ordering trick.
    """
    low, high = [], []
    for p in product(*[(None, l, h) for l, h in row]):
        k = p.count(None)
        rest = g-sum((t for t in p if t is not None), ZERO)
        if not k and rest:
            continue
        point = tuple(rest/k if t is None else t for t in p)
        if all(l <= t <= h for t, (l, h) in zip(point, row)):
            shock = sum((t-1)**2/(t+3) for t in point)
            low.append(shock)
            if k <= 1:
                high.append(shock)
    return min(low), max(high)


@lru_cache(None)
def coeff(j):
    # Direct factorial sum for (1+x)*exp(-2*x)/(1-x).
    return sum((1 if i == j else 2)*F((-2)**i, factorial(i)) for i in range(j+1))


@lru_cache(None)
def energy(X, scale, n, hybrid):
    z = max(X, default=ZERO)
    low, high = ZERO, ONE
    if hybrid and n > 0:
        # Coefficient of x^(n+2) in (1+x)*exp(-2*x).
        delta = -F(n*(-2)**(n+2), 2*factorial(n+2))
        assert delta == coeff(n+2)-coeff(n+1)
        low, high = sorted((coeff(n+1), coeff(n+1)+z*delta))
    lo = hi = ONE
    for x in X:
        p = sum(coeff(j)*x**j for j in range(n+1))*(1-x)
        lo *= (p+low*x**(n+1))/(1+x)
        hi *= (p+high*x**(n+1))/(1+x)
    return scale*(1-hi), scale*(1-lo), scale*(hi-lo)/2


@lru_cache(None)
def exp_negative(x, n):
    """Enclose exp(-x) by two consecutive alternating partial sums."""
    assert ZERO <= x < ONE
    y = term = ONE
    for i in range(1, max(70, 2*n+8)+1):
        term *= -x/i
        y += term
    return y-term, y


def case_record(lo, hi, row, a, b, steps, arg):
    return (F(lo), F(hi), tuple((F(x), F(y)) for x, y in row), F(a), F(b),
            tuple(map(F, steps)), F(arg))


def clocks(record):
    _, h, row, _, _, steps, _ = record
    return tuple(256*t/(17*(3*h+4)) for t in steps), 2*len(row)/(3*h+4)


def report_line(record):
    l, h, row, a, b, steps, arg = record
    return " ".join(map(str, [l,h,a,b,arg,len(steps),*steps,*chain.from_iterable(row)]))


def risk(amount, floor, width):
    return max(amount, floor+width)


def check_order(X, scale, n, budget, stats):
    """Check positivity, the one-order lookahead and the bisection decision."""
    assert n >= 0
    if n == 0:
        assert energy(X, scale, 0, False)[2] <= budget
        stats["zero"] += 1
        return
    assert budget > 0 and energy(X, scale, 0, False)[2] > budget
    z = max(X)
    for j in range(1, n+1):
        cap = z*abs(coeff(j+2)-coeff(j+1))*scale*sum(x**(j+1) for x in X)/2
        w = energy(X, scale, j, True)[2]
        assert 33*cap <= 34*w and w <= cap
        if 33*cap <= 34*budget:
            assert 66*energy(X, scale, j+1, True)[2] <= budget
            assert n == (j if w <= budget else j+1)
            stats["pilot_pass" if n == j else "pilot_next"] += 1
            return
    raise AssertionError("missing pilot crossing")


def check(record, fields, label, fixed, stats):
    l, h, row, a, b, steps, arg = record
    count = len(row)
    X, scale = clocks(record)
    tau = sum(steps, ZERO)
    rho = 4*tau
    s = sum(X, ZERO)
    assert 0 <= tau <= (l-1)/(16*(3*l+1)) and 0 <= s < F(1,68)
    sa, ua = section(row, a)
    lb, sb = section(row, b)
    wa, wb = a-ua, b-lb
    diameter = max(b-a, sb-sa, wb-wa)
    rad = max(diameter/2, (sb+wb-a)/3, (b-sa-wa)/3)
    pressure, load = rho*rad, rho*(b-a)/2
    if not fixed:
        y = pressure-load+arg
        assert y >= 0
        if not y and tau:
            assert fields == ["symbolic"], label
            stats["symbolic"] += 1
            return ["symbolic", "", "", "", ""]
    assert fields[0] == ("fixed" if fixed else "ok") and len(fields) == 24, (label, fields[:3])
    n, j = map(int, fields[1:3])
    (x,q,actual,load_cost,eta,e,R,loE,hiE,be,fe,cu,sh,fr,space,time,it,
     old_eta,old_R,prior_eta,prior_R) = map(F, fields[3:])
    assert (actual, load_cost) == (pressure, load)
    assert a <= x <= b
    L, U = section(row, x)
    assert L <= q <= U
    assert x == max(a, b-rad, sb+wb-2*rad)
    assert q == max(L, sb-rad, x-wa-rad)
    assert max(x-a, b-x, q-sa, sb-q, x-q-wa, wb-x+q) == rad
    assert (loE, hiE, eta) == energy(X, scale, n, True)
    old_low, old_high, old_fee = energy(X, scale, n, False)
    assert old_eta == old_fee
    assert prior_eta == energy(X, scale, j, False)[2]
    assert (R, old_R, prior_R) == tuple(risk(pressure, load, k) for k in (eta, old_eta, prior_eta))
    assert R <= old_R
    low, high = exp_negative(2*s, n)
    assert old_low <= loE <= scale*(1-high) <= scale*(1-low) <= hiE <= old_high
    if tau and n:
        delta = abs(coeff(n+2)-coeff(n+1))
        assert eta > 0 and 201*eta < 2*old_eta
        assert 201*(R-pressure) <= 2*(old_R-pressure)
        if n >= 8:
            assert 59357*eta < old_eta
            stats["late"] += 1
        assert eta <= s*delta*old_eta
        assert (eta == s*delta*old_eta) == (sum(x > 0 for x in X) == 1)
        stats["one_step" if max(X) == s else "split"] += 1
        if eta > max(X)*delta*old_eta:
            stats["above_mesh_factor"] += 1
    elif not n:
        assert (loE, hiE, eta, R) == (old_low, old_high, old_eta, old_R)
    if not tau:
        assert loE == hiE == eta == be == fe == rho == old_eta == 0
        stats["zero_clock"] += 1
    if fixed:
        assert n == j == arg
        stats["fixed"] += 1
    else:
        assert R <= pressure+arg and prior_R <= pressure+arg and 0 <= n <= j
        for k in range(n):
            assert y < energy(X, scale, k, True)[2]
        for k in range(j):
            assert y < energy(X, scale, k, False)[2]
        check_order(X, scale, n, y, stats)
        stats["fewer" if n < j else "same"] += 1
        stats["smaller" if R < prior_R else "larger" if R > prior_R else "equal"] += 1
        if eta == y:
            stats["threshold"] += 1
    assert be == scale*(1-1/prod((1+x for x in X), start=ONE)**2)
    assert fe == scale*(1-prod((1-x for x in X), start=ONE)**2)
    assert e == min(max(rho*(x-(a+b)/2), -eta), eta)
    E = (loE+hiE)/2+e
    assert loE <= E <= hiE
    assert (cu,sh,fr,space,time,it) == (rho*(x-q-count),rho*q,4*rho*count,
                                      E-rho*(x+3*count),be-E,fe-be)
    assert sum((cu,sh,fr,space,time,it)) == fe
    error = max(abs(cu-rho*(wa-count)),abs(cu-rho*(wb-count)),abs(sh-rho*sa),abs(sh-rho*sb),
                abs(space-loE+rho*(b+3*count)),abs(space-hiE+rho*(a+3*count)),abs(time-be+loE),
                abs(time-be+hiE))
    assert error == R
    stats["accepted"] += 1
    stats["plateau" if R == pressure else "positive_excess"] += 1
    return [fields[0], n, j, "floor" if R == pressure else "above",
            "smaller" if R < prior_R else "larger" if R > prior_R else "equal"]


def examples():
    yield "wedge",case_record(F(7,5),7,[(F(7,5),F(9,5)),(F(33,5),7)],8,F(42,5),
                              [F(1,1024),F(1,2048),F(1,2048)],0)
    yield "empty_time",case_record(2,2,[(2,2)],2,2,[],0)
    yield "zero_time",case_record(2,4,[(2,4)],2,4,[0,0],0)
    for l,h in [(F(2),F(4)),(F(11,4),F(2751,1000)),(F(11,10),F(20))]:
        band={F(2):"A",F(11,4):"B",F(11,10):"C"}[l]
        tau=(l-1)/(16*(3*l+1))
        for k in (1,3,16):
            for bits in (0,8,24,53,80,128,160):
                eps=F(1,2**bits) if bits else ZERO
                row=[(l,h)]*2
                yield f"band{band}_k{k}_b{bits}",case_record(l,h,row,2*l,2*h,[tau/k]*k,eps)
    sample=case_record(2,4,[(2,4)]*2,4,8,[F(1,448),F(1,448),F(1,224)],0)
    X,A=clocks(sample)
    for n in [1,2,3,4,7,8,12]:
        cost=energy(X,A,n,True)[2]
        for t in [-1,0,1]:
            yield f"contact_{n}_{t}",sample[:-1]+(cost*(1+F(t,2**64)),)
    rng=Random(4944437)
    values=list(map(F,[2,3,4,6,7,10]))
    for j in range(72):
        n=j%4+1
        pairs=[sorted(rng.choices(values,k=2)) for _ in range(n)]
        row=list(zip(sorted(a for a,b in pairs),sorted(b for a,b in pairs)))
        lo=sum(a for a,b in row)
        hi=sum(b for a,b in row)
        a,b=sorted([lo+F(rng.randrange(9),8)*(hi-lo) for _ in range(2)])
        weights=rng.choices(list(range(9)),k=j%5+1)
        if not sum(weights): weights[0]=1
        H=[F(k,112*sum(weights)) for k in weights]
        yield f"box_{j}",case_record(2,10,row,a,b,H,[ZERO,F(1,2**20),F(1,2**65)][j%3])


def boundary_examples():
    row = [(2,4)]*2
    T = F(1,112)
    # Three automatic examples, including equality at the first positive order.
    for label, eps in (("zero_edge",F(1,960)), ("one_edge",F(1,20391840)),
                       ("below_edge",F(1,20391841)), ("tight",F(1,10**30))):
        yield label, False, case_record(2,4,row,4,8,[T],eps)
    for ix, weights in enumerate(((1,), (0,1,0), (1,1), (1,2,5), (0,8,39,0,1), (1,)*12)):
        steps = tuple(T*k/sum(weights) for k in weights)
        rec = case_record(2,4,row,4,8,steps,0)
        X, scale = clocks(rec)
        for n in (0,1,2,3,4,7,8,12,20):
            yield f"order_{ix}_{n}", True, rec[:-1]+(F(n),)
            width = energy(X, scale, n, True)[2]
            for j, factor in enumerate((1-F(1,2**96), ONE, 1+F(1,2**96))):
                yield f"edge_{ix}_{n}_{j}", False, rec[:-1]+(width*factor,)
    for n in (0,1,2,8,20):
        yield f"still_{n}", True, case_record(2,4,row,4,8,[0,0],n)
    for n in (0,1,2,7,8):
        yield f"wp1_{n}", True, case_record(2,7,[(2,F(5,2)),(F(13,2),7)],
                                          F(69,8),9,[F(1,128)],n)
    yield "wp1", False, case_record(2,7,[(2,F(5,2)),(F(13,2),7)],F(69,8),9,[F(1,128)],0)
    # Rational bands near the maximizing pressure, at the last permitted time.
    for k in (10, 1000, 10**6):
        l = 1 + F(1763834207*k//10**9, k)
        t = (l-1)/(16*(3*l+1))
        for j, h in enumerate((l, l+F(1,k))):
            for n in (1,2,8):
                yield f"limit_{k}_{j}_{n}", True, case_record(l,h,[(l,h)],l,h,[t],n)


def suite():
    invalid = {"bad_denominator": "2 5 2 4 1/0 0 2 5",
               "bad_missing": "2 5 2 4 0 0 2",
               "bad_unordered": "2 10 6 7 0 0 2 10 3 4",
               "bad_step": "2 4 4 8 0 1 -1/10 2 4 2 4",
               "bad_time": "2 4 4 8 0 1 1/111 2 4 2 4",
               "bad_sum": "2 4 3 8 0 0 2 4 2 4",
               "bad_tol": "2 4 4 8 -1 0 2 4 2 4"}
    lines = [label+" "+report_line(rec) for label, rec in examples()]
    lines += [label+" "+raw for label, raw in invalid.items()]
    assert len(lines) == 166
    assert hashlib.sha256(("\n".join(lines)+"\n").encode()).hexdigest() == LEGACY
    malformed = {"bad_denominator", "bad_missing"}
    lines += [label+(" order " if fixed else " auto ")+report_line(rec)
              for label, fixed, rec in boundary_examples()]
    for i, raw in enumerate(("order 2 5 2 4 -1 0 2 5", "order 2 5 2 4 1/2 0 2 5",
                             "auto 2 5 2 4 0 1", "auto 2 5 2 4 -/2 0 2 5",
                             "auto 2 5 2 4 0 -1 2 5", "scan 2 5 2 4 1 0 2 5")):
        label = f"malformed_{i}"
        malformed.add(label)
        lines.append(label+" "+raw)
    for i, raw in enumerate(("order 2 4 4 8 2 1 -1/112 2 4 2 4", "order 2 4 4 8 0 1 1/111 2 4 2 4",
                             "auto 2 4 2 4 0 0", "auto 1 4 2 4 0 0 2 4", "auto 2 4 2 4 0 0 2 5",
                             "auto 2 4 4 2 0 0 2 4", "order 2 5 4 4 0 0 5 3")):
        label = f"invalid_{i}"
        invalid[label] = raw
        lines.append(label+" "+raw)
    assert len(set(line.split()[0] for line in lines)) == len(lines)
    return lines, malformed, invalid


def parse(line):
    label, *words = line.split()
    fixed = words[0] == "order"
    if fixed or words[0] == "auto":
        words.pop(0)
    l, h, a, b, arg, k, *data = words
    m = int(k)
    return label, fixed, case_record(l,h,zip(data[m::2],data[m+1::2]),a,b,data[:m],arg)


def main():
    if not __debug__:
        raise RuntimeError("Do not disable assertions when checking certificates")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--lean", nargs="+", default=[sys.executable, str(ROOT/"run.py"), "hybrid"])
    args = parser.parse_args()
    out = args.out
    out.mkdir(exist_ok=True, parents=True)
    lines, malformed, invalid = suite()
    inputs = "\n".join(lines)+"\n"
    (out/"cases.in").write_text(inputs)
    run = subprocess.run(args.lean, input=inputs, text=True, capture_output=True)
    (out/"cases.out").write_text(run.stdout)
    (out/"stderr.log").write_text(run.stderr)
    run.check_returncode()
    assert not run.stderr, run.stderr
    answers = run.stdout.splitlines()
    assert len(answers) == len(lines)
    data = {"first_166": Counter(), "additional": Counter()}
    rows = []
    for i, (line, result) in enumerate(zip(lines, answers)):
        group = "first_166" if i < 166 else "additional"
        stats = data[group]
        stats["total"] += 1
        label, *fields = result.split()
        assert line.startswith(label+" ")
        if label in malformed or label in invalid:
            kind = "malformed" if label in malformed else "invalid"
            assert fields == [kind], result
            stats[kind] += 1
            row = [kind, "", "", "", ""]
        else:
            _, fixed, rec = parse(line)
            try:
                row = check(rec, fields, label, fixed, stats)
            except AssertionError as ex:
                raise AssertionError(f"{label} failed verification") from ex
        rows.append([group, label, *row])
    with (out/"orders.csv").open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["group", "case", "status", "hybrid", "original", "bound", "vs_original_bound"])
        w.writerows(rows)
    data["total"] = data["first_166"] + data["additional"]
    info = json.dumps(data, sort_keys=True, indent=2)+"\n"
    (out/"summary.json").write_text(info)
    print(info, end="")


if __name__ == "__main__":
    main()
