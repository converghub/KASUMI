"""Curved P2 fluxes, both frozen targets and the effect of faithful writes."""

import unittest
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import factorial, inf, nextafter
from pathlib import Path
from types import SimpleNamespace

import numpy as np

from solvers import simplex
from solvers.certify import Graph, contrast, replay
from solvers.face import Faces
from solvers.moments import integrated

if __package__:
    from . import moment_oracle as oracle
else:
    import moment_oracle as oracle


RECORDS = Path(__file__).resolve().parents[2] / "research" / "records" / "force-write"


def reference_pair(d):
    vertices = [np.zeros(d), *np.eye(d), -np.eye(d)[-1]]
    edges = [p for p in combinations(range(d + 2), 2) if p != (d, d + 1)]
    mids = {p: k for k, p in enumerate(edges, d + 2)}
    return mids, np.array(
        [*vertices, *[(vertices[i] + vertices[j]) / 2 for i, j in mids]]
    )


def pair(d, order=None, seed=285):
    """Two curved cells sharing a face, with different local numberings."""
    mids, x = reference_pair(d)
    # A global quadratic warp bends even the interface. The perturbation
    # couples all coordinates so the faces are generally not planar.
    points = x + (x + np.roll(x, 1, axis=1)) ** 2 / 32
    points[:, -1] += x[:, 0] ** 2 / 16
    top = tuple(range(d + 1)) if order is None else order
    bottom = (d + 1, *reversed(range(d)))
    nodes, index, sign = [], [], []
    faces = {}
    for cell in (top, bottom):
        nodes.append([*cell, *(mids[tuple(sorted(p))] for p in combinations(cell, 2))])
        local = [tuple(sorted(cell[:i] + cell[i + 1 :])) for i in range(d + 1)]
        sign.append([1 if side not in faces else -1 for side in local])
        index.append([faces.setdefault(side, len(faces)) for side in local])
    # The lower apex carries a single test degree of freedom. It is
    # disjoint from all free exterior faces.
    free = np.asarray([d + 1 not in side for side in faces])
    rng = np.random.default_rng(seed)
    velocity = rng.standard_normal(points.shape)
    velocity[d + 1] = 0
    raw = rng.standard_normal(len(faces))
    stored = raw.copy()
    stored[free] += rng.standard_normal(sum(free))
    return {
        "nodes": np.asarray(nodes),
        "face": np.asarray(index),
        "sign": np.asarray(sign),
        "free": free,
        "body": np.array([d + 1]),
        "points": points,
        "velocity": velocity,
        "raw": raw,
        "stored": stored,
        "lift": stored - raw,
        "weight": rng.uniform(0.125, 2, len(faces)),
        "pressure": rng.standard_normal(2),
    }


def rationals(values):
    return list(map(Q, values.tolist()))


def add(x, y):
    return [a + b for a, b in zip(x, y, strict=True)]


def dot(values, coefficients):
    return sum(values[k] * c for k, c in coefficients.items())


def improve(graph, data, rounds):
    """Create optional witnesses, independently of the exact test oracle."""
    incidence = np.zeros((len(data["face"]), len(data["free"])))
    for i, idx in enumerate(data["face"]):
        incidence[i, idx] = data["sign"][i]
    free = incidence[:, data["free"]]
    matrix = (free * data["weight"][data["free"]]) @ free.T
    return graph.improve(lambda rhs: np.linalg.solve(matrix, rhs), rounds)


class MomentChecks(unittest.TestCase):
    def check_fluxes(self, data):
        raw = oracle.face_integrals(data)
        nums, den = integrated(data, data["points"])
        self.assertEqual(raw, [Q(x, den) for x in nums])
        return raw

    def check_rows(self, graph, data):
        rows = oracle.reaction_rows(data)
        for row, encoded in zip(rows, graph.goals, strict=True):
            self.assertEqual(
                [Q(x, graph.P) for x in encoded],
                [x for x, live in zip(row, data["free"], strict=True) if live],
            )
        return rows

    def check_magnitudes(self, data, doc, raw):
        applied = add(raw, rationals(data["lift"]))
        denom = int(doc["denominator"])
        peak_input = max(
            abs(a - b) for a, b in zip(raw, rationals(data["raw"]), strict=True)
        )
        peak_cell = max(map(abs, oracle.net(data, applied)))
        self.assertEqual(Q(int(doc["max_input_numerator"]), denom), peak_input)
        self.assertEqual(Q(int(doc["max_cell_numerator"]), denom), peak_cell)
        self.assertEqual(doc["fixed_input"], "integrated_p2_with_stored_change")
        self.assertTrue(all(int(x) == 0 for x in doc["lift_offsets"]))

    def check_enclosure(self, doc, values, *, width=None):
        self.assertEqual(doc["labels"], list(values))
        goals = [{key: 1} for key in values]
        goals.extend(
            {key: (i * j % 11 - 5) for j, key in enumerate(values, 1)}
            for i in range(1, 11)
        )
        for coef in goals:
            exact = dot(values, coef)
            lo, hi = contrast(doc, coef)
            self.assertLessEqual(lo, exact)
            self.assertLessEqual(exact, hi)
            if width is not None:
                self.assertLess(hi - lo, width)

    def test_quadrature(self):
        # The two independent cubature rules exactly reproduce all
        # monomials up to the highest degree used by the oracle.
        for d in (2, 3):
            for dim, degree, rule, factor in (
                (d - 1, d + 1, list(oracle._surface_rule(d)), 1),
                (d, 3, list(oracle._hammer(d)), factorial(d)),
            ):
                for exps in product(range(degree + 1), repeat=dim):
                    if sum(exps) > degree:
                        continue
                    expected = Q(factor, factorial(dim + sum(exps)))
                    for power in exps:
                        expected *= factorial(power)
                    value = Q(0)
                    for pt, weight in rule:
                        for x, power in zip(pt[-dim:], exps, strict=True):
                            weight *= x**power
                        value += weight
                    self.assertEqual(value, expected)

    def test_all_orderings(self):
        for d in (2, 3):
            for order in permutations(range(d + 1)):
                data = pair(d, order)
                raw = self.check_fluxes(data)
                # Reverse only the global orientation of the common face.
                (joint,) = np.flatnonzero(np.bincount(data["face"].ravel()) == 2)
                data["sign"][data["face"] == joint] *= -1
                raw[joint] *= -1
                self.assertEqual(self.check_fluxes(data), raw)

    def test_reject_folded_pair_before_solving(self):
        for d in (2, 3):
            mids, points = reference_pair(d)
            lam, w = simplex.quadrature(d, 4)
            _, df = simplex.basis(lam)
            for order in permutations(range(d + 1)):
                data = pair(d, order)
                nodes = data["nodes"]
                boundary = np.array(
                    [
                        row[simplex.vertices(d, i)]
                        for row in nodes
                        for i in range(d + 1)
                        if row[i] < d
                    ]
                )
                for same in (False, True):
                    x = points.copy()
                    if same:
                        # Keep distinct IDs and regular elements. Place both
                        # cells above the shared face with unequal heights.
                        x[d + 1, -1] = 2
                        for i in range(d):
                            x[mids[i, d + 1]] = (x[i] + x[d + 1]) / 2
                    _, det, _ = simplex.geometry(x[nodes], df)
                    grid = SimpleNamespace(
                        points=x,
                        coords=x[nodes],
                        nodes=nodes,
                        m=2,
                        d=d,
                        np2=nodes.shape[1],
                        lam=lam,
                        vol=det @ w,
                        boundary=boundary,
                        labels=["outlet"] * len(boundary),
                    )
                    if same:
                        with self.assertRaisesRegex(ValueError, "同じ側"):
                            Faces(grid)
                    else:
                        self.assertEqual(len(Faces(grid).keys), 2 * d + 1)

    def test_exact_shear_map(self):
        # The shear bends the common trace without changing the volume.
        # With u(X)=X the integrated divergence is d times that volume.
        for d in (2, 3):
            data = pair(d)
            _, points = reference_pair(d)
            points[:, -1] += points[:, 0] * (1 - points[:, 0]) / 4
            data.update(points=points, velocity=points)
            raw = self.check_fluxes(data)
            self.assertEqual(oracle.net(data, raw), [Q(1, factorial(d - 1))] * 2)
            data["velocity"] = np.ones_like(points)
            self.assertEqual(oracle.net(data, self.check_fluxes(data)), [0, 0])

    def test_witnesses(self):
        for d, seed in product((2, 3), range(4)):
            data = pair(d, seed=seed)
            if seed == 0:
                # Force the integrated flux denominator beyond 192 bits.
                data["points"][0, 0] = 2.0**-297
            raw = self.check_fluxes(data)
            if seed == 0:
                self.assertGreater(max(x.denominator.bit_length() for x in raw), 192)
            (target,) = oracle.project(data, raw)
            graph = Graph(data, moments=True)
            rows = self.check_rows(graph, data)
            origin = add(raw, rationals(data["lift"]))
            values = oracle.readings(data, origin, target, rows)
            self.assertTrue(all(values.values()))
            good = improve(graph, data, 3)
            bad = np.random.default_rng(seed).standard_normal(good.shape) * 2.0**45
            for witness, tol in ((good, Q(1, 10**60)), (bad, None)):
                doc = graph.record(witness)
                self.check_magnitudes(data, doc, raw)
                self.check_enclosure(doc, values, width=tol)

    def test_bad_input(self):
        for d in (2, 3):
            for key in ("points", "lift"):
                data = pair(d)
                del data[key]
                with self.assertRaises(ValueError):
                    Graph(data, moments=True)
                data = pair(d)
                data[key].flat[0] = np.nan
                with self.assertRaises(ValueError):
                    Graph(data, moments=True)
                data = pair(d)
                data[key] = data[key].astype(np.float32)
                with self.assertRaises(ValueError):
                    Graph(data, moments=True)
            data = pair(d)
            data["points"][:, -1] = 0
            with self.assertRaises(ValueError):
                Graph(data, moments=True)

            data = pair(d)
            data["body"] = np.array([d])
            with self.assertRaisesRegex(ValueError, "open boundary"):
                Graph(data, moments=True)

            data = pair(d)
            data["lift"][~data["free"]] = 1
            with self.assertRaisesRegex(ValueError, "prescribed"):
                Graph(data, moments=True)

            # Swap the shared and exterior face IDs on only one side.
            data = pair(d)
            data["face"][0, [0, d]] = data["face"][0, [d, 0]]
            with self.assertRaises(ValueError):
                Graph(data, moments=True)

            # Equal coordinates do not allow a second midpoint ID.
            data = pair(d)
            old = d + 2
            data["nodes"][1, data["nodes"][1] == old] = len(data["points"])
            for key in ("points", "velocity"):
                data[key] = np.vstack((data[key], data[key][old]))
            with self.assertRaises(ValueError):
                Graph(data, moments=True)

            # A pair of overlapping elements has coincident zero fluxes
            # even when the two outward normal directions agree.
            data = pair(d, tuple(reversed(range(d + 1))))
            data["velocity"].fill(0)
            data["points"][data["nodes"][1]] = data["points"][data["nodes"][0]]
            with self.assertRaisesRegex(ValueError, "orientations"):
                Graph(data, moments=True)

    def test_across_blocks(self):
        # Store the two traces of one face in separate 2048-cell blocks.
        data = pair(2)
        first = self.check_fluxes(data)
        copies = 2048
        for key in ("nodes", "face", "sign"):
            size = {"nodes": len(data["points"]), "face": len(data["raw"]), "sign": 0}[
                key
            ]
            shifted = data[key][:, None] + np.arange(copies)[None, :, None] * size
            data[key] = shifted.reshape(-1, data[key].shape[1])
        for key in ("points", "velocity", "raw"):
            data[key] = np.concatenate([data[key]] * copies)
        values, den = integrated(data, data["points"])
        self.assertEqual(values, [x * den for x in first] * copies)
        # Reverse only one side of the first pair. The flux comparison
        # alone would pass since the velocity now vanishes everywhere.
        data["sign"][copies, 0] *= -1
        data["velocity"].fill(0)
        with self.assertRaisesRegex(ValueError, "orientations"):
            integrated(data, data["points"])

    def write_choices(self, raw, stored, lift):
        """Shifts relative to the actual archived subtraction, per free face."""
        faithful, ties, away = {}, {}, {}
        for i, (x, y, a) in enumerate(zip(raw, stored, lift, strict=True)):
            ideal = y - x
            if a == ideal:
                continue
            b = Q(nextafter(float(a), inf if ideal > a else -inf))
            self.assertLess(min(a, b), ideal)
            self.assertLess(ideal, max(a, b))
            self.assertLessEqual(abs(ideal - a), abs(ideal - b))
            faithful[i] = b - a
            if 2 * ideal == a + b:
                # In the spacing of this pair, the actual significand is even.
                self.assertEqual((a / (b - a)) % 2, 0)
                ties[i] = faithful[i]
                if abs(b) > abs(a):
                    away[i] = ties[i]
        return faithful, ties, away

    def check_choices(self, row, shifts, comparisons, counts):
        # Each face can choose independently from both adjacent floats
        # (faithful) or just the equal-distance pair (nearest). This is
        # an exhaustive enumeration, not sampling or a probability model.
        total, *positive = counts
        self.assertEqual(1 << len(shifts), total)
        sums = [Q(0)]
        for i, delta in shifts.items():
            sums += [s + row[i] * delta for s in sums]
        for (exact, (lo, hi)), n in zip(comparisons, positive, strict=True):
            self.assertEqual(sum(s > -exact for s in sums), n)
            self.assertEqual(sum(s > -lo for s in sums), n)
            self.assertEqual(sum(s < -hi for s in sums), total - n)

    def check_fixed_peak(self, data, installed, shifts):
        # The unique maximizer touches no variable face. Every other cell
        # remains below it even if its incident shifts are chosen adversely.
        imbalance = oracle.net(data, installed)
        peak = max(range(len(imbalance)), key=lambda i: abs(imbalance[i]))
        for i, (faces, signs) in enumerate(
            zip(data["face"].tolist(), data["sign"].tolist(), strict=True)
        ):
            if i == peak:
                self.assertTrue(shifts.keys().isdisjoint(faces))
                continue
            changes = [s * shifts.get(f, 0) for f, s in zip(faces, signs, strict=True)]
            lo = imbalance[i] + sum(min(0, x) for x in changes)
            hi = imbalance[i] + sum(max(0, x) for x in changes)
            self.assertLess(max(-lo, hi), abs(imbalance[peak]))

    def check_cube_x_choices(self, data, exact, target, rows, p2, faithful, ties, away):
        self.assertEqual(list(ties), [65, 99, 118, 156, 170, 220, 223])
        self.assertEqual(away, {99: -Q(1, 2**58), 118: -Q(1, 2**57)})
        self.assertEqual(ties[170], -Q(1, 2**57))
        self.assertEqual(ties[156], Q(1, 2**59))
        self.assertEqual(faithful[233], Q(1, 2**57))
        self.assertNotIn(233, ties)
        self.assertTrue(all(p2[1] + rows[0][i] * s < 0 for i, s in ties.items()))

        # The original witnesses resolve force but are too loose to order
        # the squared errors. Make one new witness block at the archived
        # lift and share it unchanged across all four alternatives.
        refined = improve(Graph(data, moments=True), data, 1)

        def trial(ids):
            # Re-run the certificate with the same witnesses, changing only
            # the indicated stored corrections. Check the translated force
            # interval and an independent exact evaluation for every trial.
            lift = rationals(data["lift"])
            for i in ids:
                lift[i] += faithful[i]
            changed = {**data, "lift": np.array(lift, dtype=np.float64)}
            self.assertEqual(rationals(changed["lift"]), lift)
            graph = Graph(changed, moments=True)
            doc = graph.record(changed["witness"])
            self.check_magnitudes(changed, doc, exact)
            installed = add(exact, lift)
            values = oracle.readings(data, installed, target, rows)
            self.check_enclosure(doc, values)
            tight = graph.record(refined)
            self.check_enclosure(tight, values)
            interval = contrast(doc, {"force_x": 1})
            shift = sum(rows[0][i] * faithful[i] for i in ids)
            self.assertEqual(interval, tuple(x + shift for x in p2))
            return (
                interval,
                contrast(tight, {"error_squared": 1}),
                oracle.net(data, installed),
                oracle.net(data, add(rationals(data["raw"]), lift)),
            )

        # A uniform change to ties-away, or one non-nearest neighbor.
        (lo, hi), *_ = trial(away)
        self.assertTrue(Q("2.6063e-21") < lo <= hi < Q("2.6064e-21"))
        (lo, hi), *_ = trial([233])
        self.assertTrue(Q("6.2713e-19") < lo <= hi < Q("6.2714e-19"))

        # Both alternatives are nearest on every face. Changing just face
        # 156 moves two same-sign cell residuals strictly toward one another
        # at fixed sum. Thus every finite p-norm for p>1 strictly decreases,
        # but the force error reverses sign and grows more than tenfold.
        old, old_sq, a, ra = trial([118, 170])
        new, new_sq, b, rb = trial([118, 156, 170])
        self.assertTrue(Q("6.55199e-32") < old_sq[0] <= old_sq[1] < Q("6.55200e-32"))
        self.assertTrue(Q("6.55114e-32") < new_sq[0] <= new_sq[1] < Q("6.55115e-32"))
        self.assertLess(new_sq[1], old_sq[0])
        self.assertTrue(Q("-5.783e-20") < old[0] <= old[1] < Q("-5.782e-20"))
        self.assertTrue(Q("5.972e-19") < new[0] <= new[1] < Q("5.973e-19"))
        self.assertTrue(old[1] < 0 < -10 * old[0] < new[0])
        changed = [i for i, (x, y) in enumerate(zip(a, b, strict=True)) if x != y]
        self.assertEqual(changed, [69, 111])
        i, j = changed
        self.assertTrue(a[i] < b[i] < b[j] < a[j] < 0)
        self.assertEqual(a[i] + a[j], b[i] + b[j])
        self.assertEqual(max(map(abs, a)), max(map(abs, b)))
        self.assertEqual(sum(map(abs, a)), sum(map(abs, b)))
        self.assertTrue(all(abs(rb[k]) < abs(ra[k]) for k in changed))

    def check_archive(self, name, axes, faithful_counts, nearest_counts, signs):
        directory = RECORDS / name
        with np.load(directory / "projection.npz", allow_pickle=False) as arrays:
            data = dict(arrays)
        record = replay(directory)
        moments = replay(directory, moments=True)
        raw, stored, lift = (rationals(data[key]) for key in ("raw", "stored", "lift"))
        exact = self.check_fluxes(data)
        self.check_magnitudes(data, moments, exact)
        rows = self.check_rows(Graph(data, moments=True), data)

        # Solve for both exact equilibria without using the stored pressure
        # or witnesses. Compare the whole graph and signed combinations.
        original, reprojection = oracle.project(data, raw, exact)
        # The independently solved and integrated ideal is an oracle only
        # for this test. Recovery itself sees the saved witnesses alone.
        from solvers.recovery import recover

        graph = Graph(data, moments=True)
        with self.assertRaises(ValueError):
            recover(record, axes)
        values = oracle.readings(data, reprojection, exact, rows)
        for direction in [
            *np.eye(graph.d, dtype=int).tolist(),
            axes,
            [i - 2 for i in range(graph.d)],
        ]:
            target = sum(values["force_" + key] * t for key, t in zip("xyz", direction))
            for factor in (Q(1), Q(980.1) * Q(1.0911) ** 2 * Q(0.333) ** (graph.d - 1)):
                found = recover(moments, direction, factor)
                a, b = map(Q, found["interval"])
                self.assertLessEqual(a, target * factor)
                self.assertLessEqual(target * factor, b)
                self.assertEqual(found["ideal_hex"], float(target * factor).hex())
                if name == "cube-x" and tuple(direction) == (1, 0, 0) and factor == 1:
                    self.assertEqual(found["written_hex"], "0x1.f7337959eb598p-5")
                    self.assertEqual(found["ideal_hex"], "0x1.f7337959eb599p-5")
        saved = oracle.readings(data, stored, original, rows)
        applied = oracle.readings(data, add(raw, lift), original, rows)
        integrated_values = oracle.readings(data, add(exact, lift), reprojection, rows)
        self.check_enclosure(record, saved, width=Q(1, 10**65))
        self.check_enclosure(moments, integrated_values, width=Q(1, 10**26))
        c = dict(zip(record["labels"][2:], axes, strict=True))
        pre = contrast(record, c)
        post = contrast(record, c, lift=True)
        p2 = contrast(moments, c)
        before, after, effective = (
            dot(v, c) for v in (saved, applied, integrated_values)
        )
        for target, (lo, hi), sign in zip(
            (before, after, effective), (pre, post, p2), signs, strict=True
        ):
            self.assertLessEqual(lo, target)
            self.assertLessEqual(target, hi)
            self.assertGreater(min(sign * lo, sign * hi), 0)
            self.assertLess(hi - lo, Q(1, 10**40))
        for x, y in zip(pre, post, strict=True):
            self.assertEqual(y - x, after - before)
        row = [
            sum(x * w for x, w in zip(col, axes, strict=True))
            for col in zip(*rows, strict=True)
        ]
        faithful, ties, away = self.write_choices(raw, stored, lift)
        comparisons = [(after, post), (effective, p2)]
        self.check_choices(row, faithful, comparisons, faithful_counts)
        self.check_choices(row, ties, comparisons, nearest_counts)
        self.check_fixed_peak(data, add(exact, lift), faithful)
        if name == "cube-x":
            self.check_cube_x_choices(
                data, exact, reprojection, rows, p2, faithful, ties, away
            )

    # Each count triple gives (total, positive lifted, positive P2).
    # Signs are for the archived (stored, lifted, P2) errors.
    def test_drag(self):
        self.check_archive("drag", (1, 0), (2, 1, 0), (2, 1, 0), (1, -1, -1))

    def test_cylinder(self):
        self.check_archive("cylinder", (3, -1), (2, 1, 0), (1, 0, 0), (1, -1, -1))

    def test_cube_x(self):
        self.check_archive(
            "cube-x", (1, 0, 0), (2048, 1356, 1172), (128, 56, 44), (1, -1, -1)
        )

    def test_cube_z(self):
        self.check_archive("cube-z", (0, 0, 1), (128, 47, 0), (32, 10, 0), (-1, 1, -1))


if __name__ == "__main__":
    unittest.main()
