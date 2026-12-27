"""Exact projection tests for the one-sided outlet rates of WP 20."""

import json
import unittest
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import factorial, inf, nextafter
from unittest.mock import patch

import numpy as np

from solvers import outlet_projection as op
from solvers.certify import _bits
from solvers.simplex import vertices

if __package__:
    from . import moment_oracle as oracle
    from .test_moments import RECORDS, pair
else:
    import moment_oracle as oracle
    from test_moments import RECORDS, pair


def one_cell(d, change):
    """The only outlet is sum(x)=1. A uniform velocity points into it."""
    corners = np.vstack((np.zeros(d), np.eye(d)))
    points = np.vstack([corners, [(a + b) / 2 for a, b in combinations(corners, 2)]])
    velocity = np.zeros_like(points)
    velocity[:, -1] = -1
    a = 1 / factorial(d - 1)
    raw = np.zeros(d + 1)
    raw[0], raw[-1] = -a, a
    lift = np.zeros_like(raw)
    lift[0] = change
    return {
        "points": points,
        "nodes": np.arange(len(points))[None, :],
        "velocity": velocity,
        "raw": raw,
        "stored": raw + lift,
        "lift": lift,
        "face": np.arange(d + 1)[None, :],
        "sign": np.ones((1, d + 1), int),
        "body": np.array([], int),
        "weight": np.ones(d + 1),
        "free": np.arange(d + 1) == 0,
        "pressure": np.zeros(1),
    }


def inlet_integral(d, r):
    """Integral of (r-x1)_+ with cross-section 1 in 2D, 1-x1 in 3D."""
    t = min(Q(1), max(Q(0), r))
    base = r * t - t * t / 2
    return base if d == 2 else base - r * t**2 / 2 + t**3 / 3


class Transfer(unittest.TestCase):
    def test_mixed_sign_exact_integrals(self):
        # u_d = c - x_1 - a*x_d, outlet x_d=0. The integral of
        # divergence is -a/d!, so only one compensating flux is possible.
        for d in (2, 3):
            f = factorial(d - 1)
            inputs = (
                (Q(3, 8), Q(d, 4), Q(1, 8)),
                (Q(7, 8), Q(-d, 4), Q(-1, 16)),
                (Q(-1, 8), Q(-d, 4), Q(1, 8)),
                (Q(1, 2), Q(d, 4), Q(1, 4 * f)),
            )
            mids = {p: i for i, p in enumerate(combinations(range(d + 1), 2), d + 1)}
            for order in permutations(range(d + 1)):
                edge = [mids[tuple(sorted(p))] for p in combinations(order, 2)]
                for c, a, applied in inputs:
                    data = one_cell(d, 0)
                    x = data["points"]
                    data["nodes"] = np.array([[*order, *edge]])
                    data["face"] = np.array([order])
                    data["velocity"][:, -1] = float(c) - x[:, 0] - float(a) * x[:, -1]
                    data["free"] = np.arange(d + 1) == d
                    data["lift"] = data["free"] * float(applied)
                    # Give the quadrature table zeroes. The exact nodal
                    # moments must determine both flux profiles.
                    data["raw"][:] = 0
                    data["stored"] = data["lift"].copy()
                    ideal = a / factorial(d)
                    for pressure in (-ideal, Q(11, 8)):
                        data["pressure"][0] = float(pressure)
                        b = op.certificate(data)
                        self.assertEqual(b["shift"], (ideal - applied) / 2)
                        if pressure == -ideal:
                            self.assertEqual(b["gap_squared_upper"], 0)
                            self.assertEqual(b["radius"], abs(ideal - applied) / 2)
                        for key, change in (
                            ("installed", applied),
                            ("projected", ideal),
                        ):
                            lo, hi = b[key]
                            value = inlet_integral(d, c - f * change)
                            self.assertTrue(
                                lo <= value <= hi, (order, key, lo, value, hi)
                            )

    def test_exact_affine_limits(self):
        for d in (2, 3):
            incoming = Q(1, factorial(d - 1))
            for change in (0.0, 0.25, -0.25, 2.0):
                c = op.certificate(one_cell(d, change))
                before = max(incoming - Q(change), 0)
                self.assertEqual(c["installed"], (before, before))
                self.assertEqual(c["shift"], -Q(change) / 2)
                self.assertEqual(c["radius"], abs(Q(change)) / 2)
                a, b = c["projected"]
                self.assertLessEqual(a, incoming)
                self.assertGreaterEqual(b, incoming)
                if abs(change) < incoming:
                    self.assertIn(incoming, (a, b))

    def check_transfer(self, data):
        c = op.certificate(data)
        # Integrate each face independently, solve the full reduced graph
        # exactly, and identify mobile exterior faces by counting owners.
        origin = oracle.face_integrals(data)
        (target,) = oracle.project(data, origin)
        count = np.bincount(data["face"].ravel())
        ids = np.flatnonzero(data["free"] & (count == 1))
        writes = [origin[i] + Q(data["lift"][i]) for i in ids]
        delta = [target[i] - w for i, w in zip(ids, writes, strict=True)]
        self.assertEqual(len(ids), c["outlet_faces"])
        self.assertEqual(sum(Q(data["weight"][i]) for i in ids), c["outlet_weight_sum"])
        self.assertEqual(sum(delta), 2 * c["shift"])
        # For *every* admissible trace, twice the centred change of the
        # inward integral is bounded by this total variation.
        self.assertLessEqual(sum(map(abs, delta)), 2 * c["radius"])
        info = op.report(c)
        for name in ("installed", "projected"):
            a, b = c[name]
            lo, hi = info[name]["outward"]
            self.assertTrue(0 <= Q(lo) <= a <= b <= Q(hi))
            self.assertEqual(tuple(map(Q, info[name]["exact"])), (a, b))
        return c

    def test_frozen_meshes(self):
        for name in ("drag", "cylinder", "cube-x", "cube-z"):
            with (
                self.subTest(name=name),
                np.load(RECORDS / name / "projection.npz", allow_pickle=False) as data,
            ):
                c = self.check_transfer(dict(data))
                self.assertLess(c["radius"], Q(1, 10**11))
                frozen = RECORDS.parent / "simplex" / "outlet" / f"{name}.json"
                self.assertEqual(op.report(c), json.loads(frozen.read_text()))

    def test_inexact_pressure_and_arbitrary_weights(self):
        for d in (2, 3):
            for seed in range(4):
                data = pair(d, seed=seed)
                data["pressure"] *= 1024
                data["weight"][data["free"]] *= 0.125
                self.check_transfer(data)

    def test_component_must_have_its_own_outlet(self):
        # Put two disconnected channels into a single global numbering.
        # Swap the owner on every interior face and permute face IDs.
        for d in (2, 3):
            for seed in range(8):
                a, b = pair(d, seed=seed), pair(d, seed=seed + 100)
                b["points"] += 4
                b["nodes"] += len(a["points"])
                b["body"] += len(a["points"])
                b["face"] += len(a["free"])
                data = {k: np.concatenate([a[k], b[k]]) for k in a}
                fs = data["face"]
                interior = np.flatnonzero(np.bincount(fs.ravel()) == 2)
                data["sign"][np.isin(fs, interior)] *= -1
                order = np.random.default_rng(seed).permutation(len(data["free"]))
                for k in ("raw", "stored", "lift"):
                    data[k][interior] *= -1
                for k in ("raw", "stored", "lift", "weight", "free"):
                    data[k] = data[k][order]
                data["face"] = np.argsort(order)[fs]
                self.check_transfer(data)
                second = np.unique(data["face"][2:])
                boundary = np.bincount(data["face"].ravel()) == 1
                close = second[boundary[second]]
                data["free"][close] = False
                data["lift"][close] = 0
                data["stored"][close] = data["raw"][close]
                with self.assertRaisesRegex(ValueError, "Outlet missing"):
                    op.certificate(data)

    def test_full_cell_denominators(self):
        # The theorem allows one dyadic denominator for all nodes.
        # The CLI only reads the nodes needed to trace the outlet.
        # Shift the guard bits and compare the integer trees at the root.
        rows = 0
        for name, guard in (
            ("drag", 80),
            ("cylinder", 78),
            ("cube-x", 79),
            ("cube-z", 80),
        ):
            with np.load(RECORDS / name / "projection.npz", allow_pickle=False) as raw:
                data = dict(raw)
            g = op.Graph(data, moments=True)
            active, nets, den = op.profiles(data, g)
            ids = np.flatnonzero(data["free"])[active]
            owner, side = np.nonzero(np.isin(data["face"], ids))
            order = np.argsort(data["face"][owner, side])
            nodes = data["nodes"][owner[order]]
            sx = 1 << _bits(data["points"][nodes])
            sv = 1 << max(_bits(data["velocity"][nodes]), _bits(data["lift"][ids]))
            d = g.d
            full = 2 * factorial(d + 1) * sx ** (d - 1) * sv
            self.assertEqual(den << 80, full << guard)
            pairs = list(combinations(range(d + 1), 2))
            for f, cell, j, net in zip(ids, nodes, side[order], nets, strict=True):
                face = vertices(d, j)
                mid = d + 1 + pairs.index(tuple(sorted((face[0], j))))
                points = data["points"][cell[[*face, j, mid]]]
                speeds = data["velocity"][cell[face]]
                x = [[int(Q(c) * sx) for c in v] for v in points]
                u = [[int(Q(c) * sv) for c in v] for v in speeds]
                rt = Q(data["lift"][f]) * full * factorial(d - 1)
                self.assertEqual(rt.denominator, 1)
                other = op.outlet._coefficients(d, x, u, int(rt))
                self.assertEqual([n << 80 for n in net], [n << guard for n in other])
                rows += len(net)
        self.assertEqual(rows, 448)

    def test_bad_geometry_and_mismatched_trace(self):
        data = one_cell(3, 0.25)
        data["points"][:] = 0
        with self.assertRaises(ValueError):
            op.certificate(data)
        with (
            patch.object(op.outlet, "_trace", return_value=([(0,) * 15], 1)),
            self.assertRaisesRegex(ValueError, "trace disagrees"),
        ):
            op.certificate(one_cell(3, 0.25))

    def test_root_rounds_up(self):
        for q in [Q(0), Q(1, 3), Q(1, 7) ** 2, Q(nextafter(0, inf)), Q(2**1023)]:
            r = op.root_upper(q)
            self.assertGreaterEqual(r * r, q)
            self.assertLess(r * r - q, (2 * r + 1) / q.denominator)
