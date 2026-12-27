"""Independent verification formulae. Never update a finite-volume state here."""

import math
from dataclasses import dataclass

import numpy as np


@dataclass(frozen=True)
class WedgeJump:
    beta: float
    slope: float
    pressure: float
    density: float
    mach: float
    velocity: float
    heat: float


def oblique_shock(mach, theta, g):
    """Weak attached branch, independent of the space marching flux."""
    mu = math.asin(1 / mach)
    if theta == 0.0:
        return WedgeJump(mu, math.tan(mu), 1.0, 1.0, mach, mach * math.sqrt(g), 0.0)

    def turning(b):
        square = (mach * math.sin(b)) ** 2
        den = mach**2 * (g + math.cos(2 * b)) + 2
        return 2 * (square - 1) / (math.tan(b) * den)

    l, r = mu, 0.5 * math.pi
    for _ in range(90):
        a, b = (2 * l + r) / 3, (l + 2 * r) / 3
        if turning(a) < turning(b):
            l = a
        else:
            r = b
    peak = 0.5 * (l + r)
    if turning(peak) <= math.tan(theta):
        raise ValueError(
            "離脱衝撃波は対象外です。くさび半角を小さくするか入口マッハ数を上げてください。"
        )
    l, r = mu, peak
    for _ in range(75):
        b = 0.5 * (l + r)
        if turning(b) < math.tan(theta):
            l = b
        else:
            r = b
    beta = 0.5 * (l + r)
    mn2 = (mach * math.sin(beta)) ** 2
    p = 1 + 2 * g / (g + 1) * (mn2 - 1)
    rho = (g + 1) * mn2 / ((g - 1) * mn2 + 2)
    m2n = math.sqrt((1 + 0.5 * (g - 1) * mn2) / (g * mn2 - 0.5 * (g - 1)))
    m2 = m2n / math.sin(beta - theta)
    u = m2 * math.sqrt(g * p / rho)
    slope = math.tan(beta - theta)
    heat = slope * u * (p - rho**g) / (g - 1)
    return WedgeJump(beta, slope, p, rho, m2, u, heat)


@dataclass(frozen=True)
class TubeWaves:
    pressure: float
    velocity: float
    density_l: float
    density_r: float
    speed: float
    tail: float
    rate: float


def shock_tube(pr, rr, g):
    """Stationary gases. Left rarefaction, contact and right compressive wave."""
    al, ar = math.sqrt(g), math.sqrt(g * pr / rr)
    k = (g - 1) / (g + 1)

    def right_speed(p):
        return (p - pr) * math.sqrt(2 / ((g + 1) * rr * (p + k * pr)))

    a, b = pr, 1.0
    for _ in range(75):
        p = 0.5 * (a + b)
        f = 2 * al / (g - 1) * (p ** ((g - 1) / (2 * g)) - 1.0)
        if f + right_speed(p) > 0:
            b = p
        else:
            a = p
    p = 0.5 * (a + b)
    u = right_speed(p)
    rl = p ** (1 / g)
    ratio = (p + k * pr) / (k * p + pr)
    rho = rr * ratio
    speed = ar * math.sqrt(((g + 1) * p / pr + g - 1) / (2 * g))
    tail = u - math.sqrt(g * p / rl)
    rate = (speed - u) * (p - pr * ratio**g) / (g - 1)
    return TubeWaves(p, u, rl, rho, speed, tail, rate)


def tube_averages(n, t, pr, rr, g, waves):
    """Exact averaged rho, momentum, E, tracer and pressure on each cell.

    Pressure and E are averaged independently, so the projection defect of
    H in a partially filled cell is measurable without point sampling.
    """
    dx = 1 / n
    edges = np.linspace(0.0, 1.0, n + 1)
    head = 0.5 - math.sqrt(g) * t
    tail = 0.5 + waves.tail * t
    contact = 0.5 + waves.velocity * t
    front = 0.5 + waves.speed * t
    avg = np.zeros((5, n))

    def uniform(xa, xb, r, u, p, z):
        width = np.diff(np.clip(edges, xa, xb)) / dx
        q = (r, r * u, p / (g - 1) + 0.5 * r * u * u, z, p)
        avg[:] += np.asarray(q)[:, None] * width

    uniform(0.0, head, 1.0, 0.0, 1.0, 1.0)
    uniform(
        tail, contact, waves.density_l, waves.velocity, waves.pressure, waves.density_l
    )
    uniform(
        contact,
        front,
        waves.density_r,
        waves.velocity,
        waves.pressure,
        pr ** (1 / g) * waves.density_r / rr,
    )
    uniform(front, 1.0, rr, 0.0, pr, pr ** (1 / g))
    if head < tail:
        # The sound-speed ratio is affine throughout the simple wave.
        a = 2 / (g - 1)
        vel = a * math.sqrt(g)
        slope = -(g - 1) / ((g + 1) * math.sqrt(g) * t)
        s = 1 + slope * (np.clip(edges, head, tail) - head)

        def power(exponent):
            return np.diff(s ** (exponent + 1)) / ((exponent + 1) * slope * dx)

        f0, f1, f2 = power(a), power(a + 1), power(a + 2)
        avg[0] += f0
        avg[1] += vel * (f0 - f1)
        avg[2] += f2 / (g - 1) + 0.5 * vel**2 * (f0 - 2 * f1 + f2)
        avg[3] += f0
        avg[4] += f2
    rho, m, e, z, pressure = avg
    projected = e - 0.5 * m * m / rho - z**g / (g - 1)
    return rho, pressure, float(projected.mean())
