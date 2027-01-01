"""Resolution and rejection tests for independently verified Taylor steps."""

import copy
import hashlib
import json
import unittest
from fractions import Fraction as F
from itertools import pairwise

from solvers import duo
from solvers.duo_precision import refine
from tests import check_duo
from tests.check_duo import KEYS, SCALE
from tests.check_duo_precision import verify
from tests.test_duo import experiment


def magnitude(frame):
    return max(map(abs, frame["balance"]))


class TaylorReplay(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.verified = {}
        for alpha in (0, 1, 4, 5):
            data, trace = experiment(alpha)
            result = refine(data, trace)
            accel = verify(data, trace, result)
            cls.verified[alpha] = result, accel
            if alpha == 1:
                rows = trace.splitlines()
                cls.solid_windows = [json.loads(row)[1] for row in (rows[0], rows[-1])]

    def test_solid_acceleration_reversal(self):
        # A hull spanning zero cannot establish a sign change. Check two
        # specific swept boxes from the independently replayed trajectory.
        coeff = check_duo.moments(1)
        start, end = [
            check_duo.slopes(check_duo.boxes(window), coeff)
            for window in self.solid_windows
        ]
        self.assertLess(start[2][1] + F(5, 4) * start[3][1], F("-0.00123"))
        self.assertGreater(end[2][0] + F(5, 4) * end[3][0], F("0.00035"))

    def test_loss_separation(self):
        for alpha in (0, 1, 4, 5):
            with self.subTest(alpha=alpha):
                result, accel = self.verified[alpha]
                self.assertLess(accel[1][1], 0)
                self.assertEqual(len(result["endpoints"]), 512)
                frames = result["frames"][1:]
                for frame in frames:
                    self.assertLess(2 * magnitude(frame), frame["shock"][0])
                final = frames[-1]
                self.assertLess(
                    500 * magnitude(final), min(final[k][0] for k in KEYS[4:9])
                )
                self.assertLess(final["edge"][1], 2 * SCALE)
                if alpha == 5:
                    self.assertLess(final["center"][1], SCALE)
                else:
                    self.assertGreater(final["center"][0], SCALE)
                if alpha == 0:
                    self.assertLess(final["surfaceRadius"] * 10**10, SCALE)
                    self.assertLess(magnitude(final) * 10**12, 666 * SCALE)
                if alpha == 4:
                    # Shock separation at every frame does not imply
                    # separation of all five channels at early times.
                    self.assertGreater(magnitude(frames[0]), frames[0]["drag"][0])

    def test_separate_every_observation(self):
        # The near-threshold run alone needs one more refinement.
        data, trace = experiment(alpha=4, panels=1024)
        finer = refine(data, trace)
        verify(data, trace, finer)
        for result in (
            self.verified[0][0],
            self.verified[1][0],
            finer,
            self.verified[5][0],
        ):
            for frame in result["frames"][1:]:
                self.assertLess(
                    2 * magnitude(frame), min(frame[k][0] for k in KEYS[4:9])
                )

    def test_refinement(self):
        levels = []
        for n in (32, 128):
            data, trace = experiment(panels=n)
            result = refine(data, trace)
            levels.append(result["frames"][-1])
        levels.append(self.verified[0][0]["frames"][-1])
        for broad, fine in pairwise(levels):
            self.assertLess(60 * fine["surfaceRadius"], broad["surfaceRadius"])
            self.assertLess(60 * magnitude(fine), magnitude(broad))
            for key in KEYS:
                self.assertLessEqual(broad[key][0], fine[key][0])
                self.assertGreaterEqual(broad[key][1], fine[key][1])

    def test_metadata(self):
        data, trace = experiment(panels=16)
        good = refine(data, trace)
        with self.assertRaisesRegex(ValueError, "digest"):
            verify(data, trace[:-1], good)
        for key, value in (
            ("alpha", False),
            ("steps", 32),
            ("bits", 112.0),
            ("panelSha256", ""),
            ("moments", good["moments"][:-1]),
            ("step", [0, 0]),
            ("time", "1/2"),
            ("order", 3.0),
            ("order", 2),
            ("frames", good["frames"][:-1]),
            ("endpoints", good["endpoints"][:-1]),
        ):
            with self.subTest(key=key), self.assertRaises(ValueError):
                verify(data, trace, good | {key: value})
        with self.assertRaisesRegex(ValueError, "coarse run mismatch"):
            refine(data | {"bits": 100}, trace)

    def test_endpoint_and_observations(self):
        # 48 also checks non-dyadic steps. Endpoint 2 is between frames.
        data, trace = experiment(panels=48)
        result = refine(data, trace)
        verify(data, trace, result)
        for key in ("a", "x", "shock", "rev", "input"):
            bad = copy.deepcopy(result)
            bad["endpoints"][1][KEYS.index(key)] = [0, 0]
            with (
                self.subTest(key=key),
                self.assertRaisesRegex(ValueError, "endpoint 2"),
            ):
                verify(data, trace, bad)
        for key, value in (
            ("balance", [0, 0]),
            ("center", [0, 0]),
            ("surfaceRadius", 0),
        ):
            bad = copy.deepcopy(result)
            bad["frames"][1][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                verify(data, trace, bad)

    def test_switch_not_proved(self):
        # Broaden the final panel while retaining a valid coarse enclosure.
        # It now allows either sign of edge acceleration. The old Taylor
        # endpoints cannot be accepted using this new coarse certificate.
        data, trace = experiment(panels=16)
        result = refine(data, trace)
        rows = trace.splitlines(keepends=True)
        left = tuple(duo.Box(*p) for p in json.loads(rows[-2])[-1])
        wide = tuple(duo.Box(u.lo - SCALE // 4, u.hi + SCALE // 4) for u in left)
        coeff = duo.moments()
        end = duo.advance(left, duo.Box(*data["step"]), duo.rates(wide, coeff))
        rows[-1] = (json.dumps([16, duo.ticks(wide), duo.ticks(end)]) + "\n").encode(
            "ascii"
        )
        trace = b"".join(rows)
        data["frames"][-1] = duo.record(end, coeff)
        data["panelSha256"] = result["panelSha256"] = hashlib.sha256(trace).hexdigest()
        with self.assertRaisesRegex(ValueError, "strictly negative edge"):
            verify(data, trace, result)
