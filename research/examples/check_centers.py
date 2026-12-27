"""Independent examples of free and realizable heating radii, including exact contacts."""
from pathlib import Path
from fractions import Fraction as Q
import subprocess
import argparse
import csv
import sys

ROOT = Path(__file__).resolve().parent
TWO = "wide 2 2 8 0 1/112 1/1000 1 1/112 8 58/7"
TRIPLE = "wide 3 2 8 0 1/112 1/1000 1 1/112 12 87/7 411/28"
MIX = TWO.replace("wide", "mix")
BASE = Q(2, 2205)
Z = "2@0@0 -50 + 1/2 *"
PRODUCT = f"64 {Z} -1 * +"


def order(x, r):
    return "LT" if x < r else "GT" if x > r else "EQ"


def multiply(poly):
    return " ".join(poly) + " *" * (len(poly)-1)


def questions(tag, source, a, b, targets=None):
    if targets is None:
        eps = Q(1, 2**29)
        targets = sorted({a-eps, a, (a+b)/2, b, b+eps})
    suffix = " ".join(str(q) for q in targets)
    expected = " ".join(f"{order(a,q)}/{order(b,q)}" for q in targets)
    return (f"{tag} {source} @ {suffix}", f"{tag} centers {expected}",
            [tag, a, b, len(targets)])


def cubic(k):
    # H(C) = 108/C. Set the inner left heat at distance k times
    # the free error from the extreme low heat, then read its sixth power sum.
    center = 108/(Q(108,490)+k*BASE)
    half = 488-center
    reading = 60+3*half**2
    return f"{TRIPLE} 6 5 0 {reading} 6"


def points(tag, values):
    heats = [Q(64,7)/x for x in values]
    a = (max(heats)-min(heats))/2
    b = min(max(abs(x-y) for y in heats) for x in heats)
    expr = multiply([f"{Z} {x-64} +" for x in values])
    return questions(tag, f"{MIX} 0 0 {expr} .",a,b)


def surds(tag, offsets):
    # H(C)=64/(7C)=21 sqrt(2)/200 + s. The conjugate is negative,
    # hence impossible. Rational inequalities certify 55<C<64.
    scale = Q(21,200)
    factors = []
    for s in offsets:
        if not (0 <= s <= Q(3,500) and scale**2*2 > (Q(1,7)-s)**2
                and scale**2*2 < (Q(64,385)-s)**2):
            raise AssertionError(s)
        # Normalize to a quadratic in the product, with rational coefficients.
        factors.append(f"{PRODUCT} {s*s-2*scale**2} * {-Q(128,7)*s} + {PRODUCT} * {Q(4096,49)} +")
    a = (max(offsets)-min(offsets))/2
    b = min(max(abs(x-y) for y in offsets) for x in offsets)
    return questions(tag, f"{MIX} 0 0 {multiply(factors)} .", a, b, [a, b, b+Q(1,10000)])


def suite():
    yield questions("zero", TWO.replace("1/112 1/1000 1 1/112","0 1/1000 0"), Q(), Q())
    yield questions("segment", TWO, Q(9,770), Q(9,770))
    yield questions("point", f"{MIX} 2 0 {Z} {Z} * .", Q(), Q())
    yield questions("split", f"{TRIPLE} 6 5 0 66 0", BASE, 2*BASE)
    yield questions("small", f"{TRIPLE} 6 5 0 {60+3*Q(1,256)**2} 6", BASE, BASE)
    for k in map(Q, ["1","1001/1000","4/3","3/2","5/3","2"]):
        yield questions(f"c{k.numerator}_{k.denominator}",cubic(k), BASE, k*BASE)
    for tag,x in [("left",56),("right",63),("center",Q(2*55*64,119))]:
        yield points(tag, [55,x,64])
    yield surds("radical_gap",[Q(0),Q(3,500)])
    yield surds("radical_fill",[Q(0),Q(3,1000),Q(3,500)])
    yield surds("radical_side",[Q(0),Q(1,1000),Q(3,500)])
    yield f"absent {TWO} 2 5 0 -5 0 @ 0", "absent absent", None
    yield f"malformed {TWO} @", "malformed malformed", None
    yield f"bad {TWO} @ 1/0", "bad malformed", None
    yield f"pick {TWO.replace('wide','pick')} @ 1", "pick malformed", None


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("folder", type=Path)
    p.add_argument("--lean", nargs="+", default=[sys.executable, str(ROOT.parent/"run.py"), "condition"])
    opt = p.parse_args()
    cases = list(suite())
    opt.folder.mkdir(parents=True,exist_ok=True)
    src = opt.folder/"requests.txt"
    out = opt.folder/"results.txt"
    src.write_text("".join(a+"\n" for a,b,c in cases))
    with (opt.folder/"radii.csv").open("w") as f:
        w = csv.writer(f,lineterminator="\n")
        w.writerow(["name","free","realizable","queries"])
        w.writerows([c for a,b,c in cases if c])
    with src.open() as f, out.open("w") as g:
        subprocess.run(opt.lean, stdin=f, stdout=g, check=True)
    results = out.read_text().splitlines()
    if len(results)!=len(cases):
        raise AssertionError(("answer count",len(results),len(cases)))
    for (a,b,c), answer in zip(cases,results):
        if answer != b:
            raise AssertionError((a,b,answer))
    checks = sum(c[-1] for a,b,c in cases if c)
    print(f"{len(cases)} inputs, {checks} paired decisions, all matched.")


if __name__=="__main__":
    main()
