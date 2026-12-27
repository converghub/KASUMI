"""Deterministic checks of the rational decision and coefficient selection."""
from fractions import Fraction as Q
from itertools import product

from cascade_pressure_work import Quadratic, optimum, probe, require, root_up


def allowed(p, h, y, target):
    floor = (1-y)*h
    return target <= floor or (target-floor)**2 <= p(y)


def check(p, h, count=40):
    b = p.argmin()
    # Check endpoints, the vertex, and a regular grid independently.
    grid = [Q(i, 24) for i in range(25)] + [b]
    require(0 <= b <= 1 and p(b) >= 0)
    require(all(p(b) <= p(v) for v in grid))
    require((p(b) < min(p.u, p.v)) == (abs(p.u-p.v) < p.c))
    hi0 = root_up(p.v)
    lo, hi, witness = optimum(p, h, hi0, count)
    require(0 <= witness <= 1 and hi-lo == hi0/2**count)
    require(all(allowed(p, h, y, lo) for y in grid))
    require((hi-(1-witness)*h)**2 >= p(witness) and hi >= (1-witness)*h)
    for target in [Q(0), h, h/2, hi0, lo, hi, hi+Q(1, 10**7)]:
        ok, z = probe(p, h, target)
        if ok:
            require(all(allowed(p, h, y, target) for y in grid), p, h, target, z)
        else:
            require(not allowed(p, h, z, target), p, h, target, z)
    if not h:
        require(lo*lo <= p(b) <= hi*hi)
    return lo, hi


def main():
    values = [Q(0), Q(1, 3), Q(1), Q(3)]
    count = 0
    curvatures = set()
    for a, b, z, h in product(values, repeat=4):
        p = Quadratic(a*a+z*z, b*b+z*z, (a+b)**2)
        check(p, h)
        curvatures.add((p.c > h*h)-(p.c < h*h))
        count += 1
    for h, c, u, v in product(values, (Q(-3), Q(0)), values, values):
        check(Quadratic(u, v, c), h)
        count += 1
    require(curvatures == {-1, 0, 1})
    # P(b)=(2b-1)^2 and shape=|2b-1|+(1-b)h.
    for h in (Q(0), Q(1), Q(2), Q(3)):
        lo, hi = check(Quadratic(Q(1), Q(1), Q(4)), h)
        require(lo <= min(h/2, 1) <= hi)
        count += 1
    for args in ((Quadratic(Q(1), Q(1), Q(5)), Q(0), Q(1)),
                 (Quadratic(Q(1), Q(1), Q(1)), Q(0), Q(1, 2)),
                 (Quadratic(Q(1), Q(1), Q(1)), Q(-1), Q(2))):
        try:
            optimum(*args)
        except ValueError:
            continue
        raise AssertionError("invalid initial bracket was accepted")
    print(count, "valid problems, 3 rejected brackets")


if __name__ == "__main__":
    main()
