"""One-coordinate implicit steps for sweep_stage.lean.

All certified quantities use Box. The scalar proposal is replaceable,
has no evidentiary role, and is checked on the entire inherited box.
"""

from math import isqrt
from typing import NamedTuple

from .sweep_box import ONE, Box, icbrt

ZERO = Box.of(0)
UNIT = Box.of(1)


def incidence(mesh):
    result = [[] for _ in mesh.nodes]
    for t, (tet, axes) in enumerate(zip(mesh.tets, mesh.axes, strict=True)):
        for j, node in enumerate(tet):
            g = [0, 0, 0]
            if j > 0:
                g[axes[j - 1]] = mesh.n
            if j < 3:
                g[axes[j]] = -mesh.n
            result[node].append((t, tuple(g)))
    return result


def gradient(mesh, t, q, identity=True):
    tet = mesh.tets[t]
    F = [[ZERO] * 3 for _ in range(3)]
    for j, axis in enumerate(mesh.axes[t]):
        a, b = 3 * tet[j], 3 * tet[j + 1]
        for i in range(3):
            y = mesh.n * (q[b + i] - q[a + i])
            F[i][axis] = y + 1 if i == axis and identity else y
    return F


def cross(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def positive(x):
    if x.lo <= 0:
        raise ArithmeticError(
            "could not certify positive volume, reduce step or increase precision"
        )
    return x


def norm_sq(F):
    return sum((x.square() for row in F for x in row), ZERO)


def stored(F, k):
    """Energy above the reference constant per unit reference volume."""
    J = positive(dot(F[0], cross(F[1], F[2])))
    # (J-1)^2/J = J + 1/J - 2.
    energy = (J - 1).square() / (2 * J)
    if k.hi:
        s = norm_sq(F)
        shear = k * s * (s - 3 * J.cbrt().square()) / 3
        energy += shear.positive_part()
    return J, energy


class Line(NamedTuple):
    J: Box
    D: Box
    T: Box
    N: int
    S: Box
    j: Box
    k: Box


def line(F, i, g, k):
    cof = cross(F[(i + 1) % 3], F[(i + 2) % 3])
    J = positive(dot(F[i], cof))
    D = dot(cof, g)
    if not k.hi:
        return Line(J, D, ZERO, 0, ZERO, ZERO, ZERO)
    return Line(J, D, dot(F[i], g), dot(g, g), norm_sq(F), J.cbrt(), k)


def force(e, x):
    """sweep_formula.force with p=1/2 and a rank-one coordinate row."""
    J, D, T, N, S, j, k = e
    end = positive(J + D * x)
    value = D * (1 - 1 / (J * end)) / 2
    if k.hi:
        r = end.cbrt()
        V = 2 * T + x * N
        both = 2 * S + x * V
        squares = j.square() + r.square()
        value += k * (
            (both / 3 - squares / 2) * V - both * D * (j + r) / (2 * (squares + j * r))
        )
    return value


def load(U, w):
    r = (U - w).positive_part()
    mach = (3 * r + (9 * r.square() + 16).sqrt()) / 4
    return r, mach, r * mach


def receiver(U, w, scale):
    r, M, P = load(U, w)
    s = M.square()
    loss = scale * P * r * (s - 1) / (2 * (s + 2))
    reversible = scale * M * (3 * s / (s + 2) - 1) / 2
    supplied = scale * (P * w + r * (1 + P) / 2)
    return (
        M if r.lo else (Box(0, M.hi) if r.hi else ZERO),
        loss.positive_part(),
        reversible.positive_part(),
        supplied,
    )


def residual(patch, step, m, v, A, U, w):
    x = w / step
    f = sum((force(e, x) for e in patch), ZERO)
    return 2 * m * (w - v) + (f - A * load(U, w)[2]) / step


def propose(patch, step, m, v, A, U):
    """Integer secant with a fallback bracket. Endpoints outside the
    orientation interval act as barriers, never as acceptable solutions.
    """
    data = [(e.J.mid, e.D.mid, e.T.mid, e.N, e.S.mid, e.j.mid, e.k.mid) for e in patch]
    mass, speed, area, wind = m.mid, v.mid, A.mid, U.mid
    square = ONE * ONE
    cube = square * ONE

    def sample(w):
        x = w // step
        f = 0
        for J, D, T, N, S, j, k in data:
            end = J + D * x // ONE
            if end <= 0:
                return None
            f += D * (ONE - cube // (J * end)) // (2 * ONE)
            if k:
                r = icbrt(end * square)
                V = 2 * T + x * N
                both = 2 * S + x * V // ONE
                squares = j * j + r * r
                f += (
                    k
                    * (
                        (both // 3 - squares // (2 * ONE)) * V // ONE
                        - both * D * (j + r) // (2 * (squares + j * r))
                    )
                    // ONE
                )
        r = max(wind - w, 0)
        push = r * (3 * r + isqrt(9 * r * r + 16 * square)) // (4 * ONE)
        return 2 * mass * (w - speed) // ONE + (f - area * push // ONE) // step

    g = sample(0)
    if g is None or abs(g) <= 64:
        return 0
    side = 1 if g < 0 else -1
    prev = 0
    old = g
    w = side * max(1, abs(g) * ONE // (2 * mass))
    low = 0
    high = None
    best = 0
    minimum = abs(g)
    for _ in range(160):
        g = sample(w)
        if g is not None and abs(g) < minimum:
            best, minimum = w, abs(g)
            if minimum <= 64:
                break
        if g is None or side * g >= 0:
            high = abs(w)
        else:
            low = abs(w)
        if high is not None and high - low <= 1:
            break
        trial = None
        if g is not None:
            if g != old:
                trial = side * (w - g * (w - prev) // (g - old))
            prev, old = w, g
        if trial is None or trial <= low or (high is not None and trial >= high):
            trial = (high + low) // 2 if high is not None else max(1, 2 * low)
        w = side * trial
    return best


def enclose(patch, step, m, v, A, U, trial):
    """interval_update. The residual at the trial bounds the exact root
    for every input covered by the old boxes, including the input velocity.
    """
    if m.lo <= 0 or step <= 0 or A.lo < 0:
        raise ValueError("invalid mass, time denominator or receiver area")
    w = Box.point(trial)
    G = residual(patch, step, m, v, A, U, w)
    radius = -((-G.mag * ONE) // (2 * m.lo))
    result = Box(trial - radius, trial + radius)
    x = result / step
    for e in patch:
        positive(e.J + e.D * x)
    return result, (G * w).mag
