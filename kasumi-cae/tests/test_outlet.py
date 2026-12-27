"""Analytic and independent exact checks for the outlet backflow enclosure."""

import csv
import sys
import time
import unittest
from fractions import Fraction as F
from functools import reduce
from itertools import combinations, pairwise, permutations, product
from math import factorial, inf, nextafter, pi, prod
from pathlib import Path
from random import Random
from statistics import median
from tempfile import TemporaryDirectory
from types import SimpleNamespace

import numpy as np

from solvers.outlet import (
    _BASE,
    _enclose,
    _indices,
    _outward,
    _restriction,
    _trace,
    backflow,
)
from solvers.steady import SPECS, physical


def face(d, profile, delta=0.0, curved=False, order=None):
    # The last vertex is inside x<0. The reference outlet is at x=0.
    if order is None:
        order = tuple(range(d + 1))
    vtx = np.roll(np.eye(d + 1)[:, 1:], 1, axis=1)
    vtx[-1, 0] = -1.0
    pts = list(vtx[list(order)])
    pts.extend((a + b) / 2 for a, b in combinations(pts, 2))
    local = np.asarray(pts)
    u = np.asarray([profile(*pt[1:]) for pt in local], dtype=float)
    speed = np.column_stack([u, 0.5 * u, -0.25 * u])[:, :d]
    if curved:
        y = local[:, 1].copy()
        local[:, 0] += y * (1 - y) / 8
        local[:, 1] += y * (1 - y) / 4
        if d == 3:
            z = local[:, 2].copy()
            local[:, 0] -= z * (1 - z) / 8
            local[:, 2] -= z * (1 - z) / 4
    g = SimpleNamespace(d=d, points=local, nodes=np.arange(len(pts))[None])
    f = SimpleNamespace(
        outlet=np.array([True]), owner=np.array([0]), local=np.array([order.index(d)])
    )
    return SimpleNamespace(g=g, u=speed, faces=f, change=np.array([float(delta)]))


def reference(y, z=None):
    # Outward vector area for the curved face map above, dotted with
    # velocity proportional to (1, 1/2, -1/4). All factors stay positive.
    j = 1 + (1 - 2 * y) / 4
    a = j - (1 - 2 * y) / 16
    if z is not None:
        a = a * (1 - (1 - 2 * z) / 4) - j * (1 - 2 * z) / 32
    return (y - F(1, 4)) * (y - F(3, 4)) * a


def boole(a, b, f):
    # Exact through degree five, including the Duffy integration factor.
    return (
        (b - a)
        * sum(w * f(a + (b - a) * i / 4) for i, w in enumerate((7, 32, 12, 32, 7)))
        / 90
    )


def evaluate(net, lam):
    """The polynomial as a symmetric tensor with repeated equal entries."""
    d = len(lam)
    values = dict(zip(_indices(d), net, strict=True))
    return sum(
        values[tuple(sorted(ids))] * prod(lam[i] for i in ids)
        for ids in product(range(d), repeat=d + 1)
    )


def edge_integral(coeff):
    # Independent cubic in power form. Isolate sign changes using a
    # Taylor enclosure around the midpoint of each dyadic interval.
    a, b, c, d = coeff

    def primitive(x):
        return x * (a + x * (b / 2 + x * (c / 3 + x * d / 4)))

    def visit(l, r, n):
        m = (r + l) / 2
        h = (r - l) / 2
        q = a + m * (b + m * (c + m * d))
        err = h * (
            abs(b + 2 * c * m + 3 * d * m * m) + h * (abs(c + 3 * d * m) + h * abs(d))
        )
        if q >= err:
            return F(0), F(0)
        if q <= -err:
            value = primitive(l) - primitive(r)
            return value, value
        if n == 0:
            return F(0), (err - q) * (r - l)
        x, y = visit(l, m, n - 1)
        z, w = visit(m, r, n - 1)
        return x + z, y + w

    return visit(F(0), F(1), 52)


def by_edges(flow):
    def coefficients(data):
        u, v, m = map(F, data)
        return u, 4 * m - 3 * u - v, 2 * u + 2 * v - 4 * m

    g = flow.g
    lo = hi = F(0)
    misses = True
    gauss = (np.polynomial.legendre.leggauss(4)[0] + 1) / 2
    for j in np.flatnonzero(flow.faces.outlet):
        i, k = flow.faces.keys[j]
        if g.points[i, 1] > g.points[k, 1]:
            i, k = k, i
        cell = g.nodes[flow.faces.owner[j]]
        pos = next(
            idx
            for idx, pair in enumerate(combinations(cell[:3], 2), 3)
            if set(pair) == {i, k}
        )
        ids = [i, k, cell[pos]]
        q = [F(flow.change[j]), F(0), F(0), F(0)]
        for axis, sign in ((0, 1), (1, -1)):
            _, a, b = coefficients(g.points[ids, 1 - axis])
            for power, vel in enumerate(coefficients(flow.u[ids, axis])):
                q[power] += sign * vel * a
                q[power + 1] += sign * vel * 2 * b
        misses = misses and all(
            sum(c * F(t) ** k for k, c in enumerate(q)) >= 0 for t in gauss
        )
        l, h = edge_integral(q)
        lo += l
        hi += h
    return lo, hi, misses


class Outlet(unittest.TestCase):
    def check(self, flow, truth, tolerance=1e-15):
        a, b = backflow(flow)
        self.assertLessEqual(F(a), truth)
        self.assertLessEqual(truth, F(b))
        self.assertLessEqual(b - a, tolerance)

    def test_curved_maps_and_orientation(self):
        # Recover the entire degree 3 or 4 trace at an unisolvent lattice
        # for all 6 or 24 orderings of the underlying simplex.
        for d in (2, 3):
            for order in permutations(range(d + 1)):
                flow = face(
                    d, lambda y, *z: (y - 0.25) * (y - 0.75), 0.125, True, order
                )
                nets, scale = _trace(flow)
                active = [i for i in order if i != d]
                for row in _indices(d):
                    lam = [F(row.count(i), d + 1) for i in range(d)]
                    args = [lam[active.index(k)] for k in range(1, d)]
                    self.assertEqual(
                        evaluate(nets[0], lam) / scale,
                        reference(*args) + F(factorial(d - 1), 8),
                    )
        for d in (2, 3):
            flow = face(d, lambda y, *z: (y - 0.25) * (y - 0.75), curved=True)

            def line(y, dim=d):
                if dim == 2:
                    return reference(y)
                return boole(F(0), 1 - y, lambda z: reference(y, z))

            exact = -boole(F(1, 4), F(3, 4), line)
            self.check(flow, exact, 1e-15 if d == 2 else 1e-7)

    def test_every_cut(self):
        # Every Bernstein basis vector, every directed dyadic cut and
        # every interpolation-lattice point, including volume factors.
        for d in (2, 3):

            def weights(lam, dim=d):
                return [
                    len(set(permutations(row))) * prod(lam[i] for i in row)
                    for row in _indices(dim)
                ]

            for row in _indices(d):
                lam = [row.count(i) for i in range(d)]
                w = weights(lam)
                for i, j in permutations(range(d), 2):
                    for r in range(1, _BASE):
                        transform = _restriction(d, i, j, r)
                        found = [0] * len(w)
                        for value, rule in zip(w, transform, strict=True):
                            for k, coeff in rule:
                                found[k] += value * coeff
                        old = [v * _BASE for v in lam]
                        old[i] -= r * lam[i]
                        old[j] += r * lam[i]
                        expected = [(_BASE - r) * v for v in weights(old)]
                        self.assertEqual(found, expected)

    def test_affine_cut_and_rt(self):
        self.check(face(2, lambda y: y - 0.25), F(1, 32))
        self.check(face(3, lambda y, z: y - 0.25), F(11, 384))
        self.check(face(3, lambda y, z: 0.5 - y - z), F(5, 48))
        for d in (2, 3):
            self.check(face(d, lambda *_: 0.0, -0.125), F(1, 8), 0)
            delta = nextafter(1.0, inf)
            self.check(
                face(d, lambda *_, dim=d: factorial(dim - 1), -delta),
                F(delta) - 1,
                0,
            )
            self.check(face(d, lambda *_: -1.0, 1.0), F(0), 0)
            self.check(face(d, lambda *_: 1.0), F(0), 0)
            self.check(face(d, lambda *_: -2.0), F(2, factorial(d - 1)), 0)

    def test_hidden_reversal(self):
        self.check(face(2, lambda y: (y - 0.25) * (y - 0.75)), F(1, 48))
        self.check(face(2, lambda y: (y - 0.5) ** 2), F(0))
        self.check(face(3, lambda y, z: (y - 0.25) * (y - 0.75)), F(1, 96), 1e-7)
        # Even the full boundary of the triangle can have outward
        # velocity. Here the reversal is a disk of radius 1/8.
        lo, hi = backflow(
            face(3, lambda y, z: (y - 0.25) ** 2 + (z - 0.25) ** 2 - 1.0 / 64)
        )
        self.assertLessEqual(lo, nextafter(pi, -inf) / 8192)
        self.assertLessEqual(nextafter(pi, inf) / 8192, hi)
        self.assertLess(hi - lo, 1e-7)
        # All three corners have outward velocity. Integrate inside the
        # hyperbola yz > 3/16, between y=1/4 and 3/4.
        flow = face(3, lambda y, z: 3.0 / 16 - y * z)
        h = F(3, 16)

        def primitive(y):
            return y * y / 4 - y**3 / 3 + y**4 / 8 - h * y + h * y * y / 2

        # log(3) = 2 atanh(1/2) by its rational series with a geometric tail.
        log = sum(F(1, 4**k * (2 * k + 1)) for k in range(56))
        exact = primitive(F(3, 4)) - primitive(F(1, 4)) + h * h * log / 2
        lo, hi = backflow(flow)
        self.assertLessEqual(F(lo), exact)
        self.assertLessEqual(exact + h * h * F(2, 3 * 4**56), F(hi))
        self.assertLess(hi - lo, 1e-7)

    def test_cylinders(self):
        # H=1, average speed normalized to one. The first three profiles
        # exceed 0.1% although no negative quadrature node was found.
        for length, D, cx, cy, res, U, nu, ref in [
            (1.5, 0.94, 0.79, 0.5, 3, 1.0, 0.2, 0.3333365113),
            (1.5, 0.93, 0.84, 0.515, 4, 1.0, 0.05, 0.1322370102),
            (1.5, 0.92, 0.84, 0.5, 3, 1.0, 0.1, 0.1675487699),
            (1.5, 0.9, 0.74, 0.5, 3, 0.375, 0.125, 0.0210684019),
            (2.0, 0.85, 1.0, 0.475, 3, 1.0, 0.0125, 10.0307840948),
        ]:
            with self.subTest(D=D):
                spec = SPECS["aero"]
                p = {x[0]: x[3] for x in spec["parameters"]}
                p.update(
                    shape="circle",
                    length=length,
                    height=1.0,
                    width=1.0,
                    size=D,
                    cx=cx,
                    cy=cy,
                    resolution=res,
                    speed=U,
                    nu=nu,
                    levels=0,
                )
                flow, c, _ = physical(p)
                lo, hi = backflow(flow)
                a, b, missed = by_edges(flow)
                self.assertEqual(missed, D != 0.85)
                self.assertLessEqual(F(lo), a)
                self.assertLessEqual(a, b)
                self.assertLessEqual(b, F(hi))
                self.assertLess(hi - lo, 1.0e-15)
                self.assertAlmostEqual(100 * lo / c.area, ref, places=7)
                self.assertEqual(100 * lo / c.area > 0.1, ref > 0.1)

    def test_adjacent_to_zero_and_invalid(self):
        smallest = nextafter(0.0, inf)
        flow = face(3, lambda *_: -smallest)
        self.assertEqual(backflow(flow), (0.0, smallest))
        flow.change[0] = np.nan
        with self.assertRaises(ValueError):
            backflow(flow)
        flow = face(2, lambda *_: 1.0)
        flow.g.points.fill(0.0)
        with self.assertRaises(ValueError):
            backflow(flow)
        with self.assertRaises(OverflowError):
            backflow(face(2, lambda *_: -sys.float_info.max, -sys.float_info.max))


def study():
    """Time only the enclosure and cross-check signed boundary moments."""
    import trimesh

    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(
        [
            "preset",
            "shape",
            "cells",
            "outlet_faces",
            "lo",
            "hi",
            "area",
            "signed_gap",
            "ms",
        ]
    )
    scratch = Path("build/outlet")
    scratch.mkdir(exist_ok=True, parents=True)
    with TemporaryDirectory(dir=scratch) as tmp:
        profile = Path(tmp) / "shape.csv"
        profile.write_text("x,y\n0,0\n1,0\n1,2\n0,2\n")
        solid = Path(tmp) / "shape.stl"
        trimesh.creation.box(extents=[2.0, 1.0, 0.5]).export(solid)
        for key, spec in SPECS.items():
            for idx, entry in enumerate(spec["presets"]):
                p = {x[0]: x[3] for x in spec["parameters"]}
                p.update(entry["values"])
                if p["shape"] in ("profile", "solid"):
                    p["_geometry"] = str(profile if p["shape"] == "profile" else solid)
                flow, c, _ = physical(p, thermal=key == "thermal")
                nets, scale = _trace(flow)
                signed = sum(map(sum, nets)) / (
                    scale * len(nets[0]) * factorial(flow.g.d - 1)
                )
                observed = float(flow.f[flow.faces.outlet].sum())
                gap = abs(signed - observed) / c.area
                times = []
                for _ in range(5):
                    start = time.perf_counter()
                    lo, hi = backflow(flow)
                    times.append((time.perf_counter() - start) * 1000)
                out.writerow(
                    [
                        f"{key}{idx}",
                        p["shape"],
                        flow.g.m,
                        len(nets),
                        lo,
                        hi,
                        c.area,
                        gap,
                        median(times),
                    ]
                )
                if not (0 <= lo <= hi and gap <= 1e-12):
                    raise AssertionError("Outlet sign or moment mismatch")


def stress():
    """Known factorizations in one barycentric coordinate on both simplices."""

    def multiply(coef, root):
        return (
            [-root * coef[0]] + [a - root * x for a, x in pairwise(coef)] + [coef[-1]]
        )

    def width(d, roots, sign):
        # Symmetrize the product of affine factors for the enclosure.
        def control(row):
            return sign * sum(
                prod(
                    (r.denominator if i == 1 else 0) - r.numerator
                    for r, i in zip(roots, q, strict=True)
                )
                for q in permutations(row)
            )

        net = [control(row) for row in _indices(d)]
        scale = prod(x.denominator for x in roots) * factorial(d + 1)
        l, h, s = _enclose(d, [net], scale)
        lo, hi = _outward(l, s, -1), _outward(h, s, 1)

        # Direct integral of the power polynomial between consecutive
        # roots. For the triangle the other coordinate ranges over 1-y.
        coef = reduce(multiply, roots, [sign])
        if d == 3:
            coef = multiply([-a for a in coef], F(1))

        def primitive(y):
            return sum(c * y**j / j for j, c in enumerate(coef, 1))

        cuts = [F(0), *sorted(r for r in roots if 0 < r < 1), F(1)]
        exact = sum(max(0, primitive(a) - primitive(b)) for a, b in pairwise(cuts))
        if not F(lo) <= F(l, s) <= exact <= F(h, s) <= F(hi):
            raise AssertionError((roots, sign, exact, lo, hi))
        return hi - lo

    rng = Random(31)
    for d, count in ((2, 5000), (3, 160)):
        maximum = 0.0
        for i in range(count):
            if i % 3:
                roots = [F(rng.randint(-4, 11), 8) for _ in range(d + 1)]
            else:
                bits = rng.randint(5, 1050)
                center = F(rng.randint(0, 8), 8)
                roots = [center + F(rng.randint(-7, 7), 2**bits) for _ in range(d + 1)]
            maximum = max(maximum, width(d, roots, (-1) ** i))
        print(f"Dimension {d}, {count} cases, maximum width {maximum:.6g}")


if __name__ == "__main__":
    if sys.argv[1:] == ["--study"]:
        study()
    elif sys.argv[1:] == ["--stress"]:
        stress()
    else:
        unittest.main()
