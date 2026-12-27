"""Exact finite checks for the analytic extensions of WP 04, Sections 8-9.

Independent of the sensor implementation. Enumerate vertices of three-variable
linear programs over small polygonal sections. The finite cases exercise the
geometry used in the proof. They do not establish the theorem for real data.
"""

from fractions import Fraction as F
from itertools import combinations, product


def phi(v):
    return v * v / (v + 4)


def check_numbers():
    # Section 6.4. The observation permits the entire section for 2 <= d <= 4.
    a, b = F(2), F(4)
    mx = (2 * phi(a/2) + phi(F(1)) + phi(F(3))) / 2
    my = (a - 2*phi(a/2) + b - 2*phi(b/2)) / 2
    assert (mx, my, mx + my - 3) == (F(33, 35), F(32, 15), F(8, 105))

    # Table 1. The two printed rows rounded down to five decimal places.
    expected = [(6, 55277, 103511), (10, 68768, 112511), (50, 92092, 128061),
                (100, 95904, 130602), (1000, 99576, 133051)]
    for n, first, second in expected:
        N = n**2
        L, U = F(1, n**3), F(n)
        delta = L / (16 * (3*L + 4))
        k = (1 - 2*delta) / (1 + delta)
        sigma = (N-1)*phi(L) + phi(U - (N-1)*L) - N*phi(U/N)
        frac = sigma / (U - N*L)
        lower = 2 * (k + frac) / (2 + k)
        assert int(frac*100000) == first and int(lower*100000) == second

    # Section 9.2. The second band still has a penalty at saturation.
    for L, U, start, end in [(F(1), F(3), F(45, 11), F(52, 11)),
                              (F(1), F(4), F(40, 7), F(44, 7))]:
        d0 = L + U
        K = L*U + 2*d0
        assert start == U + 2*U*(U-L)/K
        assert end == d0 + 2*(U-L)**2/K
        beta = (phi(L) + phi(U)) / d0
        assert (phi(U) + phi(start - U)) / start == 2*phi(end/2)/end == beta
        assert (start > (d0 + end)/2) == (U**2 - L**2 > L*K) == (U == 4)
        if U == 3:
            assert start / d0 == F(45, 44)
            assert (2*start-d0) / d0 == F(23, 22)
            assert 4*(start-d0)/112 == F(1, 308)
        else:
            assert 2*(end-d0) == F(18, 7) and 4*(start-d0) == F(20, 7)


def det(a, b, c):
    return (a[0]*(b[1]*c[2] - b[2]*c[1]) - a[1]*(b[0]*c[2] - b[2]*c[0])
            + a[2]*(b[0]*c[1] - b[1]*c[0]))


def direct(k, vertices, cell):
    """Solve directly for (d,x,r) with the center restricted to one cell.

    Each cell joins two vertical intervals. Faces bound its projection in the
    (d,x) plane. The loss is a maximum of absolute differences from all the
    vertices, giving six more inequalities. A minimum occurs at an epigraph
    vertex, including for a single point or a segment. All checks are exact.
    """
    a, lo, hi, b, u, v = cell
    Z = [k*d - x for d, x in vertices]
    X = [x for _, x in vertices]
    D = [d for d, _ in vertices]
    rows = [(1, 0, -1, min(D)), (-1, 0, -1, -max(D)),
            (0, 1, -1, min(X)), (0, -1, -1, -max(X)),
            (k, -1, -1, min(Z)), (-k, 1, -1, -max(Z)),
            (1, 0, 0, b), (-1, 0, 0, -a)]
    low = 0 if a == b else (u - lo)/(b - a)
    high = 0 if a == b else (v - hi)/(b - a)
    rows.extend([(low, -1, 0, low*a - lo), (-high, 1, 0, hi - high*a)])
    assert all(F(12*z).denominator == 1 for row in rows for z in row)
    rows = [tuple(int(12*z) for z in row) for row in rows]

    best = None
    for selected in combinations(rows, 3):
        A, B, C, Y = zip(*selected)
        den = det(A, B, C)
        if den == 0:
            continue
        d, x, r = det(Y, B, C), det(A, Y, C), det(A, B, Y)
        if den < 0:
            d, x, r, den = -d, -x, -r, -den
        if all(i*d + j*x + q*r <= c*den for i, j, q, c in rows):
            value = F(r, den)
            best = value if best is None else min(best, value)
    assert best is not None
    return best


def check_radii():
    # Three vertical sections at d=2,3,4. Slopes are 0, 1/2 or 1.
    # Adjacent sections may be connected or have a gap between them.
    connected = gaps = 0
    slopes = (F(0), F(1, 2), F(1))
    for increments in product(slopes, repeat=4):
        for width in slopes:
            lo = F(1, 2)
            hi = lo + width
            knots = [(F(2), lo, hi)]
            for j, (i1, i2) in enumerate(zip(increments[::2], increments[1::2])):
                lo += i1
                hi += i2
                if lo > hi:
                    break
                knots.append((F(j+3), lo, hi))
            if len(knots) < 3:
                continue
            vertices = [(d, x) for d, l, h in knots for x in (l, h)]
            X = [x for _, x in vertices]
            Y = [d-x for d, x in vertices]
            a, b = knots[0][0], knots[-1][0]
            w = b-a
            if max(X)-min(X) > w or max(Y)-min(Y) > w:
                continue
            for k in (F(1, 3), F(3, 4), F(1)):
                Z = [k*d-x for d, x in vertices]
                low, high = min(X)+min(Z), max(X)+max(Z)
                lines = [(1, -a), (-1, b), (-k/2, high/2), (k/2, -low/2)]
                breaks = {d for d, _, _ in knots}
                for (m, c), (n, e) in combinations(lines, 2):
                    if n != m and a <= (c-e)/(n-m) <= b:
                        breaks.add((c-e)/(n-m))

                def evaluate(d):
                    return max(i*d+j for i, j in lines)

                points = [direct(k, vertices, v+v) for v in knots]
                segments = [direct(k, vertices, s+t) for s, t in zip(knots, knots[1:])]
                assert points == [evaluate(v[0]) for v in knots]
                for mask in range(4):
                    # Each bit includes one of the two segments.
                    optimum = min(points + [v for j, v in enumerate(segments) if mask & (1 << j)])
                    allowed = [d for d in breaks if d.denominator == 1 or mask & (1 << (int(d)-2))]
                    val = min(evaluate(d) for d in allowed)
                    assert optimum == val and val <= w
                    if mask == 3:
                        assert val == max(w/2, (high-k*a)/(2+k), (k*b-low)/(2+k))
                        assert 2*val <= 2*(1+k)*w/(2+k)
                        connected += 1
                    else:
                        gaps += 1
    assert (connected, gaps) == (360, 1080)
    print("Exact LP comparisons", connected + gaps, "connected", connected, "with gaps", gaps)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    check_numbers()
    check_radii()
