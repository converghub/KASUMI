"""Reproduce WP12 using exact, independent rational calculations.

For two, three, four and six pressures, map closed windows through monotone
inverse branches. Intersect over slots and take a union over all permutations.
Neither the Hall table, the sign variations, the pencil test nor any numerical
root finder appears in this oracle. The design check uses rational-root
enumeration instead of the bisection and rounding algorithm.
"""
import argparse
import csv
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import permutations, product
import json
from math import ceil, factorial, isqrt, prod
from pathlib import Path
from random import Random
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
T = Q(1, 112)
BASIC = {
    2: (2, 8),
    3: (3, 6, 6),
    4: (4, 4, 6, 6),
    6: (3, 4, 4, 6, 6, 7),
}
FULL = {2: (55, 64), 3: (486, 490), 4: (3968, 3969), 6: (486*490, 486*490+4)}


def require(ok, *details):
    if not ok:
        raise AssertionError(details)


def meet(*intervals):
    if None in intervals:
        return None
    a = max(x for x, _ in intervals)
    b = min(y for _, y in intervals)
    return (a, b) if a <= b else None


def image(J, f):
    if J is None:
        return None
    a, b = map(f, J)
    return (min(a, b), max(a, b))


def merge(intervals):
    out = []
    for l, u in sorted(set(item for item in intervals if item is not None)):
        if out and l <= out[-1][1]:
            out[-1] = (out[-1][0], max(u, out[-1][1]))
        else:
            out.append((l, u))
    return tuple(out)


def branch(n, j, window):
    """Image of one sorted root's window in the product coordinate."""
    if n == 2:
        slot = [(2, 5), (5, 8)][j]
        return image(meet(slot, window), lambda p: 64-(p-5)**2)
    if n == 4:
        slot = [(2, 4), (4, 5), (5, 6), (6, 8)][j]
        J = image(meet(slot, window), lambda p: 3969-((p-5)**2-1)**2)
        return meet(J, FULL[n])
    require(n in (3, 6), n)
    slot = [(3, 4), (4, 6), (6, 7)][j if n == 3 else j//2]
    J = image(meet(slot, window), lambda p: (p-5)**3-3*(p-5))
    if n == 3:
        return image(J, lambda z: 488+z)
    # In each cubic branch take the negative and positive halves separately.
    # The middle branch goes in the reverse direction. The sextic is z²-4.
    sign = [(-2, 0), (0, 2), (0, 2), (-2, 0), (-2, 0), (0, 2)][j]
    return image(meet(J, sign), lambda z: FULL[n][1]-z*z)


def product_set(windows):
    n = len(windows)
    table = [[branch(n, i, J) for J in windows] for i in range(n)]
    return merge(meet(*(table[i][j] for i, j in enumerate(p)))
                 for p in permutations(range(n)))


def after_record(base, box, holes):
    J = meet(base, box)
    spans = [J] if J else []
    for a, b in holes:
        require(a < b, (a, b))
        spans = [new for l, u in spans for new in
                 [(l, min(a, u)), (max(b, l), u)] if new[0] <= new[1]]
    return merge(spans)


def nested(w):
    return ((Q(4), Q(6)), (5-w, 5+w), (Q(2), Q(8)))


def moments(pressures, sample):
    val = Q(4*len(pressures))
    yield val
    for j in range(1, len(pressures)):
        val += (2*T+sample)*sum((x+3)*x**(j-1) for x in pressures)
        yield val


def heat(pressures, t, C):
    # The pencil fixes e_(n-1) of the shifted pressures even when C varies.
    shifted = [p+3 for p in pressures]
    coeff = sum(prod(shifted[:i]+shifted[i+1:]) for i in range(len(pressures)))
    return 4*t*(sum(pressures)-5*len(pressures))+64*t*coeff/C


def risks(n, times, spans):
    # Distances are in heat, so the nearest allowed heat can be at either edge.
    bands = [image(J, lambda C: heat(BASIC[n], sum(times, Q()), C)) for J in spans]
    low, high = bands[-1][0], bands[0][1]
    half, mid = (high-low)/2, (high+low)/2
    move = min(max(Q(), x-mid, mid-y) for x, y in bands)
    return half, half+move


def ratio(w):
    a, b = risks(3, (T,), product_set(nested(w)))
    return b/a


def divisors(a):
    return {j for i in range(1, isqrt(a)+1) if not a % i for j in (i, a//i)}


def by_rational_roots(k):
    if k == 1:
        return Q(2)
    # The best lower-side contact x satisfies H(x)-H(490)=k*R.
    x = 108/(Q(108, 490)+k*Q(2, 2205))
    y = 488-x
    roots = {Q(a, b) for a, b in product(divisors(y.numerator), divisors(y.denominator))
             if b <= a <= 2*b and 3*a*b*b-a**3 == y*b**3}
    require(len(roots) <= 1, k, roots)
    return next(iter(roots), None)


def multiple_holes(n):
    """Make floor((n-1)/2) separated gaps with n slots, using only rational choices.

    Work inside |p-p_i| <= 1/4. For 0 <= d <= 1/8, each slot contains
    exactly one root of H(p)=d, by the endpoint signs and total degree.
    Set two rational cutoffs per group of three. Their images lie in
    separate prescribed subintervals of (0,1/8).
    """
    m = (n-1)//2
    points = tuple(Q(i+3) for i in range(n))
    top = prod(x+3 for x in points)
    bound = Q(1, 8)
    windows = []
    omissions = []

    def H(x):
        return prod(p-x for p in points)

    def endpoint(i, j):
        left = points[i]
        right = left + (-1 if i % 2 == 0 else 1)*Q(1, 4)
        require(H(left) == 0 and H(right) > bound, i, n)
        lo, hi = bound*(3*j+1)/(6*m), bound*(3*j+2)/(6*m)
        while True:
            c = (left+right)/2
            if H(c) <= lo:
                left = c
            elif H(c) >= hi:
                right = c
            else:
                return c

    for j in range(m):
        i = 2*j
        zone = 2*(m-1-j)
        l = endpoint(i, zone)
        u = endpoint(i+2, zone+1)
        x, y = sorted([top-H(l), top-H(u)])
        omissions.append((x, y))
        windows += [(l, u), (l, u)]
    windows += [(Q(2), Q(n+3))]*(n-2*m)
    base = (top-bound, top)
    spans = after_record(base, base, omissions)
    require(len(spans) == m+1, n, spans)
    return points, windows, base, spans


def local_images(points, windows, base):
    """Enumerate partial assignments on |p_i-p_i^0|<=1/4.

    A compatible C in base has one root per slot. For each requested C the
    signs at two endpoints decide membership because that root is simple.
    """
    top = prod(p+3 for p in points)

    def product_at(q):
        return top-prod(p-q for p in points)

    rows = []
    for w in windows:
        row = []
        for i, p in enumerate(points):
            slot = (p-Q(1, 4), p+Q(1, 4))
            require(meet(base, image(slot, product_at)) == base, i, base)
            interval = meet(base, image(meet(slot, w), product_at))
            if interval:
                row.append((1 << i, interval))
        rows.append(row)
    states = {0: (base,)}
    for row in sorted(rows, key=len):
        out = {}
        for mask, current in states.items():
            for slot, J in row:
                if not mask & slot:
                    out.setdefault(mask | slot, []).extend(meet(I, J) for I in current)
        states = {key: merge(val) for key, val in out.items()}
    return states.get((1 << len(points))-1, ())


def energy_bracket(n, steps, degree, upper):
    """Check the semi-discrete midpoint with a distinct alternating series."""
    clock = [Q(256)*dt/(17*(4+3*upper)) for dt in steps]
    coeff = [Q((-2)**i, factorial(i)) for i in range(degree+1)]
    poly = [z+2*sum(coeff[:i], Q()) for i, z in enumerate(coeff)]
    lo = hi = Q(1)
    for x in clock:
        p = sum(z*x**i for i, z in enumerate(poly))
        lo *= (1-x)*p/(1+x)
        hi *= ((1-x)*p+x**(degree+1))/(1+x)
    # A separate Maclaurin series for exp(-2 Σ x).
    u = -2*sum(clock, Q())
    odd = 2*degree+13
    lower = sum(u**j/factorial(j) for j in range(odd+1))
    require(lo <= lower <= lower-u**odd/factorial(odd) <= hi, degree, clock)
    full = Q(2)*n/(4+3*upper)
    backward = prod((1+x)**(-2) for x in clock)
    forward = prod((1-x)**2 for x in clock)
    return tuple(full*(1-x) for x in (hi, lo, backward, forward))


def compare(x, y):
    return "LT" if x < y else "EQ" if x == y else "GT"


@dataclass
class Job:
    name: str
    mode: str
    windows: tuple = ()
    queries: tuple = ()
    eta: Q = Q(1, 100)
    sample: Q = Q()
    steps: tuple = (T,)
    width: Q = None
    k: Q = None
    bits: int = 0
    upper: Q = Q(8)
    points: tuple = ()
    base: tuple = ()
    expected: tuple = ()

    @property
    def n(self):
        return len(self.windows)

    def request(self):
        if self.mode == "design":
            return f"{self.name} design {self.k} {self.bits}"
        if self.mode == "width":
            return f"{self.name} width {self.width}"
        if self.mode == "nested":
            out = [self.name, self.mode, self.width, self.eta]
        else:
            out = [self.name, self.mode, self.n, 2, self.upper, self.sample, sum(self.steps, Q()),
                   self.eta, len(self.steps), *self.steps,
                   *moments(self.points or BASIC[self.n], self.sample)]
            for l, u in self.windows:
                out.extend((l, u))
        if self.queries:
            out.extend(("?", *self.queries))
        return " ".join(map(str, out))

    def audit(self, text):
        f = text.split()
        require(f[0] == self.name, self.name, text)
        rec = dict(name=self.name, n=self.n or "", mode=self.mode, status=f[1])
        if self.mode == "width":
            w = self.width
            require(f[1] == "width" and len(f) == 10, text)
            gap, value = map(Q, f[2:4])
            spans = product_set(nested(w))
            require(list(map(Q, f[4:])) == [p for J in nested(w) for p in J], text)
            require(value == ratio(w), text)
            require(after_record(FULL[3], FULL[3], [(488-gap, 488+gap)] if gap else []) == spans, text)
            rec.update(gain=value)
            return rec
        if self.mode == "design":
            require(f[1] == "design" and len(f) == 7, text)
            exact = None if f[2] == "none" else Q(f[2])
            l, u, low, high = map(Q, f[3:])
            want = by_rational_roots(self.k)
            require(exact == want, self.k, text, want)
            if exact is not None:
                require(ratio(exact) == self.k, text, exact)
            require(1 <= l <= u <= 2 and u-l == Q(1, 2**(self.bits+3)), text)
            require(low == ratio(u) <= self.k <= ratio(l) == high, text)
            require(high-low <= Q(1, 2**self.bits), text)
            rec.update(gain=self.k, calibrated=exact if exact is not None else "none",
                       bits=self.bits)
            return rec

        spans = self.expected if self.points else product_set(self.windows)
        base = self.base or FULL[self.n]
        rec.update(components=len(spans))
        if self.mode == "reduce" and not spans:
            require(f == [self.name, "absent"], text)
            return rec
        if self.mode in ("record", "reduce"):
            require(f[1] == self.mode and len(f) >= 5, text)
            m = int(f[4])
            require(len(f) == 5+2*m and 0 <= m <= self.n, text)
            box = tuple(map(Q, f[2:4]))
            holes = [tuple(map(Q, f[i:i+2])) for i in range(5, len(f), 2)]
            for j, x in enumerate(holes):
                for y in holes[:j]:
                    require(not (x[0] <= y[0] <= y[1] <= x[1] or y[0] <= x[0] <= x[1] <= y[1]), text)
            clipped = after_record(base, box, holes)
            require(clipped == spans, self.request(), text, spans, clipped)
            if self.mode == "reduce":
                gaps = [(prev[1], nxt[0]) for prev, nxt in zip(spans, spans[1:])]
                require(holes == gaps and m <= (self.n-1)//2, text, gaps)
            rec.update(holes=m)
            return rec
        if self.mode == "test":
            want = ["YES" if any(l <= c <= u for l, u in spans) else "NO" for c in self.queries]
            require(f[1:] == ["test", *want], self.request(), spans, want, text)
            rec.update(probes=len(want), accepted=want.count("YES"))
            return rec
        if not spans:
            require(f == [self.name, "absent"], text)
            return rec

        free, fit = risks(self.n, self.steps, spans)
        rec.update(free=free, fit=fit)
        eps = self.eta
        if self.mode == "refine":
            R, = self.queries
            if free >= R:
                require(f == [self.name, "unattainable"], text)
                return rec
            require(len(f) == 18 and Q(f[10]) < R, text)
            eps = Q(f[17])
            require(0 < eps <= self.eta, text)
        else:
            labels = [compare(free, q)+"/"+compare(fit, q) for q in self.queries]
            require(f[17:] == labels, self.request(), labels, text)
            rec.update(paired=len(labels), discordant=sum(a[:2] != a[3:] for a in labels),
                       equal=sum(a.count("EQ") for a in labels))
        require(f[1] == self.mode, text)
        depth, degree = map(int, f[2:4])
        l, u, a, b, rh, re, joint, P, S, F, X, Y, Z = map(Q, f[4:17])
        t = sum(self.steps, Q())
        vector = BASIC[self.n]
        require(l <= spans[0][0] <= spans[-1][1] <= u, text, spans)
        require((a, b) == (heat(vector, t, u), heat(vector, t, l)), text)
        require(2*S == a+b and 2*rh == b-a and joint == max(rh, re), text)
        require(free <= joint < free+eps, text, free)
        if self.mode == "nested":
            require((l, u) == FULL[3] and joint == free and depth == 0, text)
            eps = min(eps, 2*free)
        else:
            require(depth >= 0 and 0 <= heat(vector, t, spans[-1][1])-a < eps and
                    0 <= b-heat(vector, t, spans[0][0]) < eps, text)
        require(0 <= re < eps/2, text)
        m = ceil(2*(self.n+1)/((3*self.upper+4)*eps))
        require(14**degree <= m < 14**(degree+1), degree, m)
        small, large, implicit, explicit = energy_bracket(self.n, self.steps, degree, self.upper)
        gross = 4*t*(sum(vector)+3*self.n)
        require(P+S+F == gross and F == 16*t*self.n and 2*re == large-small, text)
        require(2*(X+gross) == small+large and X+gross+Y == implicit, text)
        require(Z == explicit-implicit and P+S+F+X+Y+Z == explicit, text)
        rec.update(joint=joint, depth=depth, degree=degree)
        return rec


def probes(base, spans):
    edges = sorted({*base, *(q for J in spans for q in J)})
    return tuple(sorted({*edges, base[0]-1, base[1]+1,
                         *((Q(a)+b)/2 for a, b in zip(edges, edges[1:]))}))


def suite():
    rng = Random(120824)
    for n in range(3, 17):
        points, B, base, spans = multiple_holes(n)
        rng.shuffle(B)
        require(local_images(points, B, base) == spans, n, spans)
        args = dict(points=points, windows=tuple(B), base=base, expected=spans,
                    upper=Q(n+3))
        yield Job(f"sharp{n}", "record", **args)
        if n <= 6:
            yield Job(f"sharp{n}_reduced", "reduce", **args)
            qs = tuple(x for x in probes(base, spans) if base[0] <= x <= base[1])
            yield Job(f"sharp{n}_check", "test", queries=qs, **args)
    # Central contact in the five-rank construction, plus perturbations
    # that overlap and separate the two gaps, respectively.
    points = tuple(Q(i) for i in range(3, 8))
    base = (30240-Q(1, 8), 30240+Q(1, 8))
    for i, delta in enumerate((Q(), Q(1, 1024), -Q(1, 1024))):
        B = ((3+delta, Q(319, 64)),)*2+((Q(321, 64), 7-delta),)*2+((Q(2), Q(8)),)
        spans = local_images(points, B, base)
        require(len(spans) == (2 if i == 1 else 3), i, spans)
        require((spans[1] == (30240, 30240)) == (i == 0), i, spans)
        q = tuple(x for x in probes(base, spans) if base[0] <= x <= base[1])
        for mode in ("record", "reduce", "test"):
            yield Job(f"touch{i}_{mode}", mode, B, q if mode == "test" else (),
                      points=points, base=base, expected=spans)
    for i, w in enumerate([Q(1), Q(11, 10), Q(5, 4), Q(3, 2), Q(8, 5), Q(12, 7),
                           Q(173, 100), Q(7, 4), Q(2)]):
        B = nested(w)
        yield Job(f"map{i}", "width", width=w)
        free, fit = risks(3, (T,), product_set(B))
        e = Q(1, 2**71)
        qs = tuple(sorted({Q(-1), Q(), free-e, free, free+e, (free+fit)/2, fit-e, fit, fit+e, Q(1)}))
        yield Job(f"fast{i}", "nested", B, qs, eta=Q(1, 2**(2*i+1)), width=w)
        yield Job(f"exact{i}", "design", k=fit/free, bits=4*i)
    for i, k in enumerate([Q(3, 2), Q(729, 487), Q(5, 4), Q(4, 3), Q(7, 4), Q(9, 5),
                           Q(1397, 1372), Q(2026, 1111), Q(8191, 4096)]):
        yield Job(f"requested{i}", "design", k=k, bits=(i+1)*8)
    for i in range(30):
        k = Q(1)+Q(rng.randint(1, 1000), 1000)
        yield Job(f"target{i}", "design", k=k, bits=rng.randint(0, 100))

    # Strict nesting, indistinguishable instruments, isolated products,
    # impossible assignments, an unsorted chain, and contacts at both ends.
    windows = [
        [(2, 8), (4, 6)], [(5, 7), (2, 4)], [(5, 5), (5, 5)], [(2, 4), (4, 5)],
        [(2, 8), (2, 8)], [(4, 6), (4, 6), (2, 8)], [(4, 4), (4, 4), (7, 7)],
        [(4, 4), (4, 4), (6, 6)], [(3, 4), (4, 6), (6, 7)],
        [(3, 5), (3, 5), (5, 7), (5, 7)],
        [(4, Q(41, 8)), (Q(15, 4), 7), (4, 5), (Q(25, 8), Q(57, 8))],
        [(Q(25, 8), Q(17, 4))]*2+[(Q(21, 4), Q(27, 4))]*2+[(2, 8)]*2,
    ]
    windows += list(permutations(nested(Q(3, 2))))
    for n in BASIC:
        windows += [[(p, p) for p in BASIC[n]], [(2, 8)]*n, [(3, 3)]*n]
        for i in range(14):
            if i % 2:
                B = [(Q(p)-Q(rng.randrange(17), 8), Q(p)+Q(rng.randrange(17), 8))
                     for p in BASIC[n]]
                rng.shuffle(B)
            else:
                B = [tuple(sorted([Q(rng.randrange(12, 70), 8), Q(rng.randrange(12, 70), 8)]))
                     for _ in range(n)]
            windows.append(B)
    # In order, neither, only right, only left and neither endpoint
    # of an exclusion survives. The fourth input is inconsistent.
    windows += [[(4, Q(25, 4))]*2+[(2, 3)],
                [(Q(7, 2), Q(13, 2))]*2+[(Q(13, 2), Q(15, 2))],
                [(Q(7, 2), 6)]*2+[(3, Q(13, 2))],
                [(Q(15, 4), 6)]*2+[(4, Q(13, 2))]]
    for i, B in enumerate(windows):
        B = tuple((Q(l), Q(u)) for l, u in B)
        n = len(B)
        spans = product_set(B)
        sample = (Q(), T/2, T)[i % 3]
        yield Job(f"box{i}", "record", B, sample=sample)
        yield Job(f"point{i}", "test", B, probes(FULL[n], spans), sample=sample)
        if n < 6 or i == 11:
            yield Job(f"reduced{i}", "reduce", B, sample=sample)
        if i in (0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17):
            qs = ()
            if spans:
                a, b = risks(n, (T,), spans)
                qs = tuple(sorted({a, b, (a+b)/2, Q(1)})) if i < 13 else (b,)
            yield Job(f"solve{i}", "solve", B, qs, sample=sample if i < 12 else Q())
    pair = ((Q(2), Q(8)), (Q(4), Q(6)))
    price = risks(2, (T,), product_set(pair))[0]
    for i, q in enumerate([price, price*2, price+Q(1, 2000)]):
        yield Job(f"strict{i}", "refine", pair, (q,))
    yield Job("zero", "solve", pair, (Q(-1), Q(), Q(1)), steps=())
    yield Job("steps", "solve", pair, (price,), steps=(T/4, Q(), 3*T/4))


def controls():
    core = "solve 2 2 8 0 1/112 1/100 1 1/112 8 58/7 2 4 5 7"
    malformed = ["", core+" ?", core+" ? /9", core+" ? 4/0", core+" ? 2 ? 3",
                 core.replace("solve", "rank"), core[:-2], core.replace(" 5 ", " - "),
                 core.replace(" 58/7 ", " 1.0 "), core.replace(" 2 ", " -2 ", 1),
                 core.replace("solve", "record")+" ? 1", core.replace("solve", "test"),
                 core.replace("solve", "reduce")+" ? 1", core.replace("solve", "refine")+" ? 1 2", "width", "design 1 1/2",
                 "nested 1 1 ? ", "nested 1 1 3", "nested 1 1 ? -"]
    domain = [core.replace("2 4 5 7", "2 4 6 5"), core.replace("1/100", "0"),
              core.replace("1/112", "1/111", 1), core.replace("8 58/7", "9 58/7"),
              core.replace("8 0 1/112", "8 -1 1/112"), core.replace("2 2 8", "2 1 8"),
              "design 0 3", "design 5/2 100", "width 9/10", "nested 3/2 0", "nested 9 1"]
    for status, tests in [("malformed", malformed), ("domain", domain),
                          ("absent", [core.replace("8 58/7", "8 12")])]:
        for i, params in enumerate(tests):
            name = f"control_{status}{i}"
            yield f"{name} {params}".strip(), f"{name} {status}"


def grid_search(n, grid):
    """All multisets on a finite grid, without Hall counts or root sampling.

    Each branch image is a rational closed interval. Use one bit for each
    contact or intervening open cell. The dictionary maps an occupied-rank
    mask to all products still compatible with a partial assignment.
    """
    from math import comb
    from itertools import combinations_with_replacement

    if n == 5:
        points, B, base, _ = multiple_holes(n)
        grid = sorted({Q(2), Q(5), Q(8), *(q for J in B for q in J)})

        def ranges(i, window):
            # On the relevant half-slot, H increases from zero past 1/8
            # in the outward direction, crossing each height once up to 1/8.
            edge = points[i]+(1 if i % 2 else -1)*Q(1, 4)
            slot = tuple(sorted((points[i], edge)))
            H = lambda x: prod(p-x for p in points)
            return meet(base, image(meet(window, slot), lambda x: base[1]-H(x)))
    else:
        base = FULL[n]

        def ranges(i, window):
            return branch(n, i, window)
    intervals = list(combinations_with_replacement(grid, 2))
    table = [[ranges(i, w) for i in range(n)] for w in intervals]
    cells = sorted({*base, *(x for row in table for J in row if J for x in J)})
    axes = sorted(cells+[(Q(l)+u)/2 for l, u in zip(cells, cells[1:])])
    choices = [[(1 << i, sum(1 << j for j, t in enumerate(axes) if J[0] <= t <= J[1]))
                for i, J in enumerate(row) if J] for row in table]
    counts = [0]*(2+(n-1)//2)
    full = (1 << n)-1

    def extend(start, left, allowed):
        for j in range(start, len(choices)):
            new = {}
            for taken, bits in allowed.items():
                for rank, valid in choices[j]:
                    if not (rank & taken) and (bits & valid):
                        target = taken | rank
                        new[target] = new.get(target, 0) | (bits & valid)
            if left == 1:
                bits = new.get(full, 0)
                pieces = bin(bits & ~(bits << 1)).count("1")
                require(pieces < len(counts), n, grid, pieces, bits)
                counts[pieces] += 1
            elif not new:
                counts[0] += comb(len(choices)-j+left-2, left-1)
            else:
                extend(j, left-1, new)

    extend(0, n, {0: (1 << len(axes))-1})
    require(sum(counts) == comb(len(choices)+n-1, n), n, counts)
    require(counts[-1] > 0, n, counts)
    return dict(n=n, endpoints=list(map(str, grid)), components=counts, tested=sum(counts))


def grids():
    return [
        grid_search(2, list(range(2, 9))),
        grid_search(3, list(range(2, 9))),
        grid_search(4, [2, Q(25, 8), Q(15, 4), 4, 5, Q(41, 8), 6, 7, 8]),
        grid_search(5, None),
        grid_search(6, [2, Q(25, 8), Q(17, 4), Q(21, 4), Q(27, 4), 8]),
    ]


def timed_pairs(dest, command):
    """Compare the two verified paths only on their common nested inputs."""
    import select
    from statistics import median
    from time import perf_counter_ns

    dest.mkdir(parents=True, exist_ok=True)
    pairs = []
    medians = []
    process = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                               text=True, bufsize=1)
    try:
        for w in (Q(1), Q(3, 2), Q(2)):
            B = nested(w)
            for targets in ((), (Q(2, 2205), Q(1, 735), Q(4, 2205))):
                cases = (Job("row", "solve", B, targets), Job("row", "nested", B, targets, width=w))
                requests = tuple(job.request()+"\n" for job in cases)
                samples = []
                for j in range(5):
                    data = {}
                    for i in ((1, 0) if j % 2 else (0, 1)):
                        start = perf_counter_ns()
                        process.stdin.write(requests[i])
                        process.stdin.flush()
                        if not select.select([process.stdout], [], [], 180)[0]:
                            raise TimeoutError(requests[i])
                        line = process.stdout.readline()
                        elapsed = perf_counter_ns()-start
                        data[i] = elapsed, cases[i].audit(line)
                    slow, quick = data[0][1], data[1][1]
                    require(slow["free"] == quick["free"] == quick["joint"] <= slow["joint"], data)
                    if j:
                        a, b = data[0][0], data[1][0]
                        pairs.append(dict(width=w, targets=len(targets), pair=j, first=cases[j % 2].mode,
                                          solve_ns=a, nested_ns=b, solve_bound=slow["joint"],
                                          nested_bound=quick["joint"]))
                        samples.append((a, b))
                a, b = (median(z) for z in zip(*samples))
                row = dict(width=w, targets=len(targets), solve_ms=round(a/1e6, 4),
                           nested_ms=round(b/1e6, 4), ratio=round(a/b, 2))
                medians.append(row)
                print(row, flush=True)
        process.stdin.close()
        require(not process.stdout.read(), "excess replies")
        require(process.wait(timeout=30) == 0, process.returncode)
    finally:
        if process.poll() is None:
            process.kill()
            process.wait()
    for records, name in [(pairs, "timings"), (medians, "medians")]:
        with (dest/(name+".csv")).open("w", newline="") as out:
            writer = csv.DictWriter(out, fieldnames=list(records[0]), lineterminator="\n")
            writer.writeheader()
            writer.writerows(records)


def run(dest, command):
    tasks = list(suite())
    invalid = list(controls())
    inputs = [job.request() for job in tasks]+[line for line, _ in invalid]
    require(len(inputs) == len({s.split()[0] for s in inputs}))
    dest.mkdir(parents=True, exist_ok=True)
    requests, results = dest/"requests.txt", dest/"results.txt"
    requests.write_text("\n".join(inputs)+"\n")
    with requests.open() as inp, results.open("w") as out:
        subprocess.run(command, stdin=inp, stdout=out, timeout=1800, check=True)
    replies = results.read_text().splitlines()
    require(len(replies) == len(inputs), len(inputs), len(replies))
    records = [t.audit(s) for t, s in zip(tasks, replies)]
    for (_, want), got in zip(invalid, replies[len(tasks):]):
        require(want == got, want, got)
    fields = ("name n mode status holes components probes accepted free fit joint depth "
              "degree paired discordant equal gain calibrated bits").split()
    with (dest/"audit.csv").open("w", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=fields, lineterminator="\n")
        writer.writeheader()
        writer.writerows(records)
    counts = {field: sum(row.get(field, 0) for row in records)
              for field in ("probes", "accepted", "paired", "discordant", "equal")}
    counts.update(inputs=len(inputs), controls=len(invalid),
                  statuses={tag: sum(line.split()[1] == tag for line in replies)
                            for tag in sorted({line.split()[1] for line in replies})},
                  exact=sum(row.get("calibrated") not in (None, "none") for row in records),
                  impossible=sum(row.get("calibrated") == "none" for row in records),
                  sizes=sorted({t.n for t in tasks if t.n}),
                  max_components=max(row.get("components", 0) for row in records))
    geometry = grids()
    (dest/"grids.json").write_text(json.dumps(geometry, indent=2)+"\n")
    counts.update(grid_multisets=sum(row["tested"] for row in geometry))
    (dest/"summary.json").write_text(json.dumps(counts, indent=2)+"\n")
    print(json.dumps(counts, sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dest", type=Path, nargs="?", default=ROOT.parent/"build"/"window-cases")
    parser.add_argument("--lean", type=Path, help="optional path to standalone driver")
    parser.add_argument("--timing", action="store_true", help="run paired nested timings only")
    opts = parser.parse_args()
    action = timed_pairs if opts.timing else run
    action(opts.dest, [str(opts.lean.resolve())] if opts.lean else
        [sys.executable, "-B", str(ROOT.parent/"run.py"), "window"])
