"""Enclosures of transverse integrals on the circular strip |Z| < R/2.

All coordinates are nondimensional. No point samples, numerical quadrature
or display mesh enter these integrals.
"""

from fractions import Fraction as Q

from .impact_core import ONE, ZERO, positive
from .impact_interval import I


def _divide(n, d, upper):
    """Round an exact fraction to the integer grid in one direction."""
    return -(-n // d) if upper else n // d


def _grid(x, bits):
    scale = 1 << bits
    return I(Q((x.lo * scale) // 1, scale), Q(-((-x.hi * scale) // 1), scale))


def _atan(x, bits):
    """Three half angles reduce |x| to at most tan(π/16) < 1/5."""
    for _ in range(3):
        x = _grid(x / (1 + (1 + x**2).sqrt()), bits + 20)
    # Consecutive terms decrease, so the first omitted term bounds
    # the error for either sign, including an interval straddling zero.
    square = x**2
    power, partial = x, ZERO
    n = bits // 4 + 2
    for i in range(n):
        partial += power / (2 * i + 1)
        power = _grid(-power * square, bits + 20)
    tail = abs(power).hi / (2 * n + 1)
    return 8 * (partial + I(-tail, tail))


def _log_mean(a, b, coefficients, scale, upper):
    """One directed bound on the truncated mean of -log(1-P).

    P(v) = a v + b (1 - sqrt(1-v)). Its coefficients and those of
    C = -log(1-P) are nonnegative. From (1-P) C' = P' we obtain
    n C_n = n P_n + sum_{j=1}^{n-1} j C_j P_{n-j}.
    Store scale*P_n and scale*n*C_n as integers, rounding each recurrence
    outwards to prevent unbounded denominator growth. Average u^(2n) on
    [-1/2,1/2] by dividing by (2n+1) 4^n.
    """
    p, dc, total = [0], [0], 0
    for n, h in enumerate(coefficients, start=1):
        coefficient = b * h + (a if n == 1 else 0)
        p.append(_divide(scale * coefficient.numerator, coefficient.denominator, upper))
        cross = sum(dc[j] * p[n - j] for j in range(1, n))
        dc.append(n * p[n] + _divide(cross, scale, upper))
        total += _divide(dc[n], n * (2 * n + 1) * 4**n, upper)
    return Q(total, scale)


def _means(a, b, bits):
    """Average 1-sqrt(1-u²) and -log(1-P(u²)), including both tails."""
    # sum P_n = a+b < 1 as (R+1/2)^2 > R^2+R. Induction in the
    # recurrence above gives C_n <= sum_{j<=n} P_j <= 1. The same
    # coefficient bound holds for 1-sqrt(1-v). A geometric series
    # therefore bounds each integrated tail starting at n+1.
    n = bits // 2
    tail = Q(1, 3 * (2 * n + 3) * 4**n)
    h = Q(1, 2)
    coefficients = []
    root = Q(0)
    for j in range(1, n + 1):
        coefficients.append(h)
        root += h / ((2 * j + 1) * 4**j)
        h *= Q(2 * j - 1, 2 * j + 2)
    scale = 1 << (bits + 20)
    low = _log_mean(a.lo, b.lo, coefficients, scale, False)
    high = _log_mean(a.hi, b.hi, coefficients, scale, True)
    return I(root, root + tail), I(low, high + tail)


def section(p, bits):
    """Integrate f, 1/f and 1 in the gas and the liquid below the arc.

    x=Y+1/2 and f=1-s*x/(1+K²*x²). The primitive of f is
    x-s*log(1+K²*x²)/(2*K²). At the curved endpoint x=-1/2-R*sqrt(1-u²),
    u=Z/R, the log argument is C (1-P(u²)).
    """
    radius = p["radius"]
    slope = p["curl"] / p["shock_mach"]
    k = (1 + slope**2) / (2 * p["variation"])
    k2 = _grid(k**2, bits + 20)
    factor = slope / (2 * k2)
    right = ONE / 2
    left = -radius - 3 * right
    c = 1 + k2 * (radius + right) ** 2
    root, log_mean = _means(k2 * radius**2 / c, k2 * radius / c, bits)
    area = radius * (2 + radius)
    lower_area = radius * (1 + radius * root)

    def log_at(x):
        return (1 + k2 * x**2).log()

    log_left = log_at(left)
    weighted = area + radius * factor * (log_left - log_at(right))
    lower = lower_area + radius * factor * (log_left - c.log() + log_mean)
    # For the entropy flux, 1/f = 1 + s*x/(1+K²*x²-s*x). Complete
    # the square in the denominator. 4*K²-s² > 0 follows from ε<1.
    inverse = area
    if slope != ZERO:
        scale = (4 * k2 - slope**2).sqrt()

        def correction(x):
            z = _grid((2 * k2 * x - slope) / scale, bits + 20)
            return (1 + k2 * x**2 - slope * x).log() + (
                2 * slope / scale * _atan(z, bits)
            )

        inverse += radius * factor * (correction(right) - correction(left))
    return {
        "slope": slope,
        "K": k,
        "sound_min": positive(1 - abs(slope) / (2 * k), "入射音速の最小値"),
        "area": area,
        "lower_area": lower_area,
        "weighted": weighted,
        "lower_weighted": positive(lower, "曲面下の音速積分"),
        "gas_weighted": positive(weighted - lower, "気相の音速積分"),
        "inverse_weighted": positive(inverse, "音速の逆数の積分"),
    }
