"""Analytic minima and maxima including interior, boundary and flat extrema."""

import unittest
from fractions import Fraction as Q
from itertools import combinations, permutations

import numpy as np

from solvers.extrema import exact_range


def simplex(d, order, fn):
    vertices = [np.eye(d + 1, dtype=int)[i] for i in order]
    points = vertices + [(a + b) / 2 for a, b in combinations(vertices, 2)]
    data = np.asarray([fn(p) for p in points], np.float64)
    return np.arange(len(data))[None, :], data


class ScalarRanges(unittest.TestCase):
    def test_diagonal_quadratic_all_faces(self):
        # Minimizing sum(c_i*x_i^2) at sum(x_i)=1 gives the harmonic
        # formula, and a large linear penalty moves it to a chosen face.
        for d in [2, 3]:
            c = np.array([3, 5, 7, 11][: d + 1])
            for order in permutations(range(d + 1)):
                for n in range(2, d + 2):

                    def q(t, c=c, n=n):
                        return np.dot(c, t * t) + 32 * sum(t[n:]) - 1.5

                    conn, values = simplex(d, order, q)
                    a = 1 / sum(Q(1, int(k)) for k in c[:n]) - Q(3, 2)
                    b = Q(max(values[: d + 1]))
                    self.assertEqual(exact_range(conn, values), (a, b))
                    self.assertEqual(exact_range(conn, -values), (-b, -a))

    def test_singular_and_indefinite(self):
        for d in [2, 3]:

            def run(fn, d=d):
                return exact_range(*simplex(d, range(d + 1), fn))

            self.assertEqual(run(lambda p: 7.0), (7, 7))
            self.assertEqual(run(lambda p: (3 * p[0] - 1) ** 2), (0, 4))
            self.assertEqual(
                run(lambda p: 2 * p[0] * p[1] - 2 * p[1] * p[2]), (Q(-1, 2), Q(1, 2))
            )
            # None of the nodes are at the negative interior minimum.
            conn, v = simplex(d, range(d + 1), lambda p: np.dot(p, p) - 0.375)
            self.assertTrue(v.min() > 0)
            self.assertEqual(exact_range(conn, v)[0], Q(1, d + 1) - Q(3, 8))

    def test_shared_data(self):
        nodes = np.arange(12).reshape(2, 6)
        values = np.array(
            [1.0, 2.0, 3.0, 1.0, 2.0, 1.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0, -1000.0]
        )
        both = exact_range(nodes, values)
        a, b = [exact_range(t[None, :], values) for t in nodes]
        self.assertEqual(both, (min(a[0], b[0]), max(a[1], b[1])))
        with self.assertRaises(ValueError):
            exact_range(nodes, np.zeros(11))
        with self.assertRaises(ValueError):
            exact_range(nodes, np.full(12, np.nan))


if __name__ == "__main__":
    unittest.main()
