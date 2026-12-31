"""Independent finite checks for exact threshold and reconstruction examples."""
import json
import subprocess
import sys
import unittest
from fractions import Fraction as Q
from itertools import product
from random import Random

if __package__:
    from . import general
else:
    import general


def subsets(mask):
    """Brute-force all supersets of the signed entries."""
    for flags in product(*[(False, True) if p else (True,) for p in mask]):
        if any(flags):
            yield [i for i, selected in enumerate(flags) if selected]


def brute_budget(r, b, mask, delta):
    if all(mask) and delta > 0:
        return False
    for i in range(len(mask)):
        if b[i] < min(r[i], sum(r[:i] + r[i + 1:]) + delta):
            return False
    for s in subsets(mask):
        need = delta + 2 * (sum(r[i] for i in s) - max(r[i] for i in s))
        if sum(b[i] for i in s) < need:
            return False
    return True


def vertices(lo, hi, mask, total, delta):
    """All box corners in the slab and intersections of its planes with edges."""
    bounds = [(max(a, 0) if p else a, z) for a, z, p in zip(lo, hi, mask)]
    if any(a > z for a, z in bounds):
        return
    for x in product(*bounds):
        if abs(sum(x) - total) <= delta:
            yield x
    for i, (a, z) in enumerate(bounds):
        for other in product(*(bounds[:i] + bounds[i + 1:])):
            for t in (total - delta, total + delta):
                v = t - sum(other)
                if a <= v <= z:
                    yield other[:i] + (v,) + other[i:]


def can_fit(points, mask, total, b):
    """Intersect all individual error intervals at enumerated vertices."""
    lower, upper = [], []
    for i, p in enumerate(mask):
        left = [x[i] - b[i] for x in points]
        if p:
            left.append(0)
        lower.append(max(left))
        upper.append(min(x[i] + b[i] for x in points))
    return all(x <= z for x, z in zip(lower, upper)) and sum(lower) <= total <= sum(upper)


class Budget(unittest.TestCase):
    def check_budget(self, r, b, mask, delta):
        proof = general.budget(r, b, mask, delta)
        self.assertEqual(proof["feasible"], brute_budget(r, b, mask, delta))
        if not proof["feasible"]:
            if all(mask) and delta > 0:
                self.assertEqual(proof, dict(feasible=False, kind="negative_total",
                                             counterexample_total=-delta))
                zero = [0] * len(mask)
                self.assertFalse(general.reconstruct(zero, zero, -delta, mask, delta, b)["feasible"])
                return
            if proof["kind"] == "coordinate":
                i = proof["index"]
                need, have = min(r[i], sum(r[:i] + r[i + 1:]) + delta), b[i]
            else:
                self.assertEqual(proof["kind"], "subset")
                s = proof["indices"]
                self.assertEqual(s, sorted(set(s)))
                self.assertTrue(all(p or i in s for i, p in enumerate(mask)))
                need = delta + 2 * (sum(r[i] for i in s) - max(r[i] for i in s))
                have = sum(b[i] for i in s)
            self.assertEqual((proof["need"], proof["have"]), (need, have))
            self.assertGreater(need, have)
            obstruction = general.reconstruct([0] * len(mask), [2 * x for x in r],
                                                proof["counterexample_total"], mask, delta, b)
            self.assertFalse(obstruction["feasible"])

    def test_exhaustive_small(self):
        for n in range(1, 4):
            for mask in product([False, True], repeat=n):
                for r in product([0, 1, 2], repeat=n):
                    for b in product([0, 1, 3], repeat=n):
                        for d in (0, Q(1, 2)):
                            self.check_budget(r, b, mask, d)

    def test_nonuniform(self):
        rng = Random(307)
        for _ in range(750):
            n = rng.randint(2, 9)
            mask = [bool(rng.randrange(2)) for _ in range(n)]
            mask[rng.randrange(n)] = False
            r = [Q(rng.randrange(20), 3) for _ in mask]
            b = [x + Q(rng.randrange(20), 3) for x in r]
            self.check_budget(r, b, mask, Q(rng.randrange(12), 5))

    def test_hidden_subset_and_delayed_threshold(self):
        guard = [True] * 5 + [False] * 3
        result = general.budget([1] * 8, [3] * 5 + [1] * 3, guard)
        self.assertEqual(result, dict(feasible=False, kind="subset", indices=[5, 6, 7],
                                      need=4, have=3, counterexample_total=2))
        result = general.budget([1, 3, 3, 5], [1, 3, 3, 12], [False, True, True, True])
        self.assertEqual(result["indices"], [0, 1, 2])
        self.assertEqual(result["need"], 8)

    def test_uniform(self):
        for n in range(1, 10):
            for m in range(1, n + 1):
                guard = [False] * m + [True] * (n - m)
                for r, d in [(1, 0), (1, 2), (Q(1, 3), 7), (0, Q(1, 2)), (0, 0)]:
                    b = general.uniform_bound(r, guard, d)
                    self.assertTrue(brute_budget([r] * n, [b] * n, guard, d))
                    if b:
                        self.assertFalse(brute_budget([r] * n, [b - Q(1, 10000)] * n, guard, d))
        mask = [True] * 5 + [False] * 3
        self.assertEqual(general.uniform_bound(1, mask), Q(7, 4))
        self.assertEqual(general.uniform_bound(1, mask, 5), 3)

    def test_all_heats(self):
        # Any noisy total can be negative, even with a zero truth.
        for n in range(1, 10):
            guard = [True] * n
            b = general.uniform_bound(1, guard)
            self.assertEqual(b, Q(2 * (n - 1), n))
            self.assertTrue(brute_budget([1] * n, [b] * n, guard, 0))
            if b:
                self.assertFalse(brute_budget([1] * n, [b - Q(1, 10000)] * n, guard, 0))
            self.assertIsNone(general.uniform_bound(1, guard, "1/10"))
        self.assertEqual(general.budget([1], [1], [True]), dict(feasible=True))

    def test_large_guard(self):
        # Distinct active thresholds. Enumerating all subsets is infeasible.
        r = list(range(1, 4097))
        b = [2 * x - Q(1, 2) for x in r]
        self.assertTrue(general.budget(r, b, [False] + [True] * 4095)["feasible"])


class Reconstruction(unittest.TestCase):
    def check_center(self, proof, points, total, guard):
        self.assertTrue(proof["feasible"])
        center = proof["center"]
        self.assertEqual(sum(center), total)
        for i, p in enumerate(guard):
            if p:
                self.assertGreaterEqual(center[i], 0)
            worst = max(abs(x[i] - center[i]) for x in points)
            self.assertEqual(proof["worst"][i], worst)
            self.assertLessEqual(worst, proof["b"][i])

    def test_vertices(self):
        rng = Random(729)
        bindings, failures = set(), set()
        for _ in range(400):
            n = rng.randint(1, 5)
            guard = [bool(rng.randrange(2)) for _ in range(n)]
            guard[rng.randrange(n)] = False
            x = [Q(rng.randint(0 if p else -5, 5), 3) for p in guard]
            lo = [v - Q(rng.randrange(10), 2) for v in x]
            hi = [v + Q(rng.randrange(10), 3) for v in x]
            delta = Q(rng.randrange(8), 4)
            t = sum(x) + delta * Q(rng.randint(-2, 2), 2)
            points = set(vertices(lo, hi, guard, t, delta))
            args = dict(lo=lo, hi=hi, total=t, guard=guard, delta=delta)
            auto = general.reconstruct(**args)
            self.check_center(auto, points, t, guard)
            for i in range(n):
                for side, op in (("low", min), ("high", max)):
                    extreme = op(p[i] for p in points)
                    self.assertEqual(auto[side][i], extreme)
                    w = general.endpoint(**args, index=i, side=side)
                    self.assertEqual(w[i], extreme)
                    self.assertLessEqual(abs(sum(w) - t), delta)
                    for j in range(n):
                        self.assertTrue(lo[j] <= w[j] <= hi[j])
                        if guard[j]:
                            self.assertGreaterEqual(w[j], 0)

            sharp, witness = auto["sharp"], auto["binding"]
            bindings.add(witness["kind"])
            if witness["kind"] == "coordinate":
                i = witness["index"]
                need = (max(v[i] for v in points) - min(v[i] for v in points)) / 2
            elif witness["kind"] == "upper_sum":
                need = (t - sum(min(v[i] for v in points) for i in range(n))) / n
            else:
                s = witness["indices"]
                self.assertIn(s, subsets(guard))
                need = (sum(max(v[i] for v in points) for i in s) - t) / len(s)
            self.assertEqual(need, sharp)
            if sharp:
                self.assertFalse(can_fit(points, guard, t, [sharp - Q(1, 100000)] * n))
            b = [Q(rng.randint(1, 10), 3) for _ in x]
            fixed = general.reconstruct(**args, b=b)
            self.assertEqual(fixed["feasible"], can_fit(points, guard, t, b))
            if fixed["feasible"]:
                self.check_center(fixed, points, t, guard)
            else:
                failures.add(fixed["failure"]["kind"])
        for kinds in (bindings, failures):
            self.assertEqual(kinds, {"coordinate", "lower_sum", "upper_sum"})

    def test_all_positive_vertices(self):
        rng = Random(4201)
        for _ in range(250):
            n = rng.randint(1, 5)
            guard = [True] * n
            x = [Q(rng.randrange(6), 2) for _ in guard]
            lo = [v - Q(rng.randrange(4), 2) for v in x]
            hi = [v + Q(rng.randrange(6), 3) for v in x]
            delta = Q(rng.randrange(8), 2)
            total = sum(x) + delta * rng.choice([-1, 0, 1])
            points = set(vertices(lo, hi, guard, total, delta))
            result = general.reconstruct(lo, hi, total, guard, delta)
            self.assertTrue(points)
            if total < 0:
                self.assertFalse(result["feasible"])
                self.assertEqual(result["failure"]["kind"], "negative_total")
                self.assertFalse(can_fit(points, guard, total, [1000] * n))
            else:
                self.check_center(result, points, total, guard)
                suboptimal = result["sharp"] - Q(1, 100000)
                self.assertFalse(can_fit(points, guard, total, [suboptimal] * n))
            b = [Q(rng.randint(0, 10), 3) for _ in x]
            fixed = general.reconstruct(lo, hi, total, guard, delta, b)
            self.assertEqual(fixed["feasible"], can_fit(points, guard, total, b))
            if fixed["feasible"]:
                self.check_center(fixed, points, total, guard)

    def test_zero_width_and_negative_total(self):
        z = general.reconstruct([-4, -1], [0, -1], -1, [True, False])
        self.assertEqual((z["sharp"], z["center"]), (0, [0, -1]))
        w = general.reconstruct([1, 0], [1, 0], -4, [True, False], 5)
        self.assertEqual((w["sharp"], w["center"]), (4, [0, -4]))

    def test_sharp_universal_example(self):
        mask = [True] * 5 + [False] * 3
        for d in [0, "1/2", 2, 5]:
            optimum = general.uniform_bound(1, mask, d)
            actual = general.reconstruct([0] * 8, [2] * 8, 2 - Q(d), mask, d)
            self.assertEqual(actual["sharp"], optimum)
            self.assertFalse(general.reconstruct([0] * 8, [2] * 8, 2 - Q(d), mask, d,
                                                b=[optimum - Q(1, 128)] * 8)["feasible"])

    def test_inconsistent(self):
        for lo, hi, t, mask in [([1], [0], 0, [False]), ([1], [2], 3, [False]),
                               ([1], [2], 0, [False]), ([-2, 0], [-1, 1], 0, [True, False])]:
            with self.assertRaises(ValueError):
                general.reconstruct(lo, hi, t, mask)


class Exchange(unittest.TestCase):
    def test_conservative_extreme(self):
        rng = Random(8743)
        for n in range(1, 7):
            for _ in range(50):
                r = [Q(rng.randrange(6), rng.randrange(1, 6)) for _ in range(n)]
                w = [Q(rng.randrange(-3, 4), rng.randrange(1, 4)) for _ in range(n)]
                result = general.exchange(w, r)
                v = result["witness"]
                self.assertEqual(len(v), n)
                self.assertEqual(sum(v), 0)
                self.assertTrue(all(abs(y) <= b for y, b in zip(v, r)))
                self.assertEqual(sum(a * y for a, y in zip(w, v)), result["bound"])
                points = vertices([-y for y in r], r, [False] * n, 0, 0)
                peak = max(abs(sum(a * y for a, y in zip(w, x))) for x in points)
                self.assertEqual(result["bound"], peak)
                self.assertEqual(general.exchange([a + 9 for a in w], r)["bound"], peak)

    def test_phase_and_ties(self):
        for w in product((0, 1), repeat=4):
            r = [1, 2, 3, 4]
            selected = sum(a * b for a, b in zip(w, r))
            self.assertEqual(general.exchange(w, r)["bound"], min(selected, 10 - selected))
        self.assertEqual(general.exchange([], [])["bound"], 0)
        self.assertEqual(general.exchange([1, 3, 7], [0, 0, 0])["bound"], 0)
        self.assertEqual(general.exchange([1, 5, 5, 6], [2, 3, 9, 1])["witness"],
                         [-2, Q(1, 4), Q(3, 4), 1])
        for w, r in [([1], [1, 0]), ([0], [-1]), ("0", [0]), ([True], [0]), ([1], [1.2])]:
            with self.assertRaises(ValueError):
                general.exchange(w, r)


class Inputs(unittest.TestCase):
    def test_invalid(self):
        for number in (True, 1.0, "1/0", 1j, "", "1e3", "0.5 ", "NaN", None):
            with self.assertRaises(ValueError):
                general.uniform_bound(number, [False])
        for guard in (None, [], [None], [0], [True, False, "false"]):
            with self.assertRaises(ValueError):
                general.budget([1], [1], guard)
        for r, b, d in [([-1], [0], 0), ([0], [0], -1), ([1], [-2], 0),
                        ([1], [1, 2], 0), ([1, 2], [1], 1), ("1", [1], 0)]:
            with self.assertRaises(ValueError):
                general.budget(r, b, [False], d)
        for i, side in [(False, "high"), (-1, "low"), (1, "low"), (0, "wrong")]:
            with self.assertRaises(ValueError):
                general.endpoint([0], [2], 1, [False], i, side)

    def cli(self, inp, *args):
        return subprocess.run([sys.executable, "-B", general.__file__, *args], input=inp,
                              text=True, capture_output=True, check=False)

    def test_cli(self):
        demo = json.loads(self.cli("", "--demo").stdout)
        self.assertEqual(demo["universal"], "29/16")
        self.assertEqual(demo["result"]["sharp"], "13/8")
        out = self.cli(json.dumps(dict(op="reconstruct", **demo["report"])))
        self.assertEqual(json.loads(out.stdout), demo["result"])
        ex = '{"op":"exchange","weights":[1,0,1,0],"r":[4,2,3,1]}'
        self.assertEqual(json.loads(self.cli(ex).stdout),
                         dict(bound="3", median="1", witness=["12/7", "-2", "9/7", "-1"]))
        inp = '{"op":"uniform","r":"0.75","guard":[false,false,true],"delta":0}'
        self.assertEqual(json.loads(self.cli(inp).stdout), {"bound": "1"})
        for bad in ["[]", "{}", inp.replace('"0.75"', "0.75"), inp.replace('"0.75"', 'NaN'),
                    inp.replace('"r":', '"r":1,"r":'), inp.replace("delta", "err")]:
            result = self.cli(bad)
            self.assertEqual(result.returncode, 2)
            self.assertFalse(result.stdout)


if __name__ == "__main__":
    unittest.main()
