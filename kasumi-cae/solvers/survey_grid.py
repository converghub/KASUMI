"""Observation schedule and stopped energy increments for the moving arc.

This is the open, reduced comparison problem of ImpactPortBook. One grid
has m quadrature layers per material, n backward Euler steps and j residual
sweeps per step. A zero-sweep run keeps both stream velocities frozen.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from math import ceil

from .impact_core import ONE, ZERO, positive
from .impact_interval import I


def power(x, n):
    """Enclose x**n in logarithmically many products with bounded mantissas."""
    if type(n) is not int or n < 0:
        raise ValueError("指数は非負の整数で指定してください。")
    y = ONE
    x = x.outward()
    while n:
        if n % 2:
            y = (y * x).outward()
        n //= 2
        if n:
            x = (x * x).outward()
    return y


def paired_power(x, y, n):
    """Return x^n, y^n and the divided difference, including x=y.

    Direct subtraction loses even the sign of the iteration error when
    a nearly converged iteration and backward Euler are indistinguishable
    at the working precision. The third entry is a polynomial with
    positive coefficients for positive inputs.
    """
    if type(n) is not int or n < 0:
        raise ValueError("指数は非負の整数で指定してください。")
    a = b = ONE
    c = ZERO
    x, y = x.outward(), y.outward()
    for bit in bin(n)[2:]:
        c = (c * (a + b)).outward()
        a, b = (a * a).outward(), (b * b).outward()
        if bit == "1":
            c = (a + y * c).outward()
            a, b = (a * x).outward(), (b * y).outward()
    return a, b, c


@dataclass(frozen=True)
class Grid:
    m: int
    n: int
    j: int

    def __post_init__(self):
        if (
            any(type(x) is not int for x in (self.m, self.n, self.j))
            or min(self.m, self.n) <= 0
            or self.j < 0
        ):
            raise ValueError(
                "層数と時間分割数は正の整数、反復回数は非負の整数で指定してください。"
            )

    def array(self):
        return [self.m, self.n, self.j]


def target(p):
    return Grid(p["layers"], p["steps"], p["sweeps"])


def replays(T):
    """ImpactDesignSchedule. The switch is an exact rational comparison."""
    return (
        Grid(1, 1, 5 * ceil(T)),
        Grid(1, 1, 0),
        Grid(1, 64, 2) if T <= Q(7, 4) else Grid(1, max(8, ceil(2 * T)), 0),
    )


def probes(d):
    return d, Grid(d.m, d.n, 0), Grid(d.m, 2 * d.n, 0)


def cut(h):
    return 2 * h / positive((2 * h).exp() - 1, "時間積分の分母")


def factors(T, d):
    """Coefficients for any target with a positive sweep count."""
    if d.j == 0:
        raise ValueError("三誤差を復元する対象には少なくとも一回の反復が必要です。")
    h = I(T / d.n)
    c = cut(h)
    release = positive(1 - I(-2 * T).exp(), "抵抗による減衰")
    b = 1 / (1 + h)
    p = h / (1 + h)
    eps = power(p, d.j)
    gap = (p * eps).outward()
    theta = (b + gap).outward()
    stopped, implicit, dd = paired_power(theta, b, 2 * d.n)
    gain = positive((1 - stopped) / release, "停止計算の増幅率")
    exact = (1 - implicit) / release
    damping = -positive((gap * dd / release).outward(), "反復誤差係数の絶対値")
    speed = positive(exact - c, "時間誤差係数")
    return {
        "cut": c,
        "eps": eps,
        "gain": gain,
        "exact": exact,
        "speed": speed,
        "damping": damping,
        "net": gain - c,
    }


def increment(T, d, U, C, nu, k):
    """Simulate a probe without using allocated heats or exact reference data.

    The kinetic decrement is computed from the stopped trajectory.
    Subtract the actual right-endpoint sum of the prescribed drain via
    its geometric and arithmetic sums. U is initial kinetic energy,
    C is mass times the squared shear gradient.
    """
    dt = I(T / d.n)
    loss = ZERO
    if d.j:
        eps = power(dt / (1 + dt), d.j)
        theta = (1 + dt * eps) / (1 + dt)
        loss = U * (1 - power(theta, 2 * d.n))
    sink = U * cut(dt) * (1 - I(-2 * T).exp())
    shear = C / (12 * d.m**2) * T * (2 * nu - k * (T + dt) / 2)
    return loss - sink - shear


def deviations(d, g, drag, fluid, solid):
    a, b = fluid / 4, solid / 28
    return (
        -(a + b) / d.m**2,
        g["speed"] * drag + (a - b) / (d.n * d.m**2),
        g["damping"] * drag,
    )
