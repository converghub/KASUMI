"""Certified samples and transverse mass for the infinite strip experiment.

The smooth transition and amplitudes agree with medium_ribbon_curve.lean
and stream_cut_formula in medium_ribbon.lean. Integration is an external
interval calculation. No floating point constants enter the bounds.
"""

from fractions import Fraction
from functools import lru_cache

from .sweep_box import BITS, ONE, Box

_ZERO = Box.point(0)
_UNIT = Box.point(ONE)


def _exp_negative(y: Fraction) -> Box:
    """Enclose exp(-y) for nonnegative y by alternating sums and squaring."""
    if y >= BITS:
        # e > 2. Even a positive exact result can be smaller than one tick.
        return Box(0, 1)
    if not y:
        return _UNIT
    shifts = max(0, y.numerator.bit_length() - y.denominator.bit_length() + 2)
    x = Box.of(y / (1 << shifts))  # exact argument is in [0, 1/2]
    term = partial = _UNIT
    for k in range(1, 26):
        term = term * x / k
        partial = partial - term if k % 2 else partial + term
    # The degree-25 and degree-26 polynomials bracket exp(-x).
    value = Box(partial.lo, (partial + term * x / 26).hi)
    for _ in range(shifts):
        value = value**2
    return Box(max(0, value.lo), min(ONE, value.hi))


def _transition(u: Fraction) -> Box:
    if u <= 0:
        return _ZERO
    if u >= 1:
        return _UNIT
    if u > Fraction(1, 2):
        return 1 - _transition(1 - u)
    v = _exp_negative(1 / u - 1 / (1 - u))
    return v / (1 + v)


def ribbon_error(modes: int) -> Box:
    """Sharp spatial truncation error, attained at 2**(-modes-1)."""
    if type(modes) is not int or modes < 0:
        raise ValueError("モード数には非負整数を指定してください")
    exponent = modes * (modes + 2)
    return Box.point(ONE >> exponent) if exponent <= BITS else Box(0, 1)


def ribbon_value(t: Fraction, modes: int) -> Box:
    """Truncated transverse profile at exact material coordinate t."""
    if type(t) not in (Fraction, int):
        raise TypeError("物質座標には整数または有理数を指定してください")
    if type(modes) is not int or modes < 0:
        raise ValueError("モード数には非負整数を指定してください")
    scaled = 2 * Fraction(t)
    if scaled <= 0:
        return _ZERO
    for n in range(modes):
        if 4 * scaled >= 5:
            break
        if 4 * scaled > 3:
            # Disjoint supports imply at most one nonzero term.
            return ribbon_error(n) * _transition(2 - abs(8 * (scaled - 1)))
        scaled *= 2
    return _ZERO


@lru_cache(maxsize=8)
def _shape_square(panels: int) -> Box:
    """Enclose the integral of S² over [0,1].

    By reflection it is 1/2 minus twice the integral over [0,1/2] of
    F(y) = v/(1+v)² where y = 1/u - 1/(1-u), v = exp(-y).
    For k = 1,...,4 the derivatives in y are (-1)^k v P_k(v)/(1+v)^(k+2).
    The coefficient lists of P_k are (1,-1), (1,-4,1), (1,-11,11,-1),
    (1,-26,66,-26,1), hence |F^(k)| ≤ (k+1)! v since 0 ≤ v ≤ 1.
    Also |y^(k)| ≤ 2 k! u^(-k-1). The fourth derivative in u is bounded
    by (1920+2304+288+576+96) v u^-8 using the chain rule. This is at
    most 5184 * 8 * 8! since v ≤ e² exp(-1/u) and exp(1/u) ≥ u^-8 / 8!.
    Smoothness extends the estimate to zero.
    """
    # Composite Simpson on panels of two half-steps, h = 1/(4*panels).
    # Twice the integral has absolute quadrature error at most M h^4/180.
    denom = 4 * panels
    total = _UNIT / 4  # endpoint values at 0 and 1/2
    for i in range(1, 2 * panels):
        y = Fraction(denom * (denom - 2 * i), i * (denom - i))
        v = _exp_negative(y)
        total += (4 if i % 2 else 2) * v / (1 + v) ** 2
    bound = Box.of(Fraction(5184 * 8 * 40320, 180 * denom**4)).hi
    return _UNIT / 2 - 2 * total / (3 * denom) + Box(-bound, bound)


@lru_cache(maxsize=16, typed=True)
def tail_mass(panels: int = 4096, modes: int = 6) -> Box:
    """Enclose the complete integral 6 ∫₀¹ (infinite transverse profile)² dt.

    At positive material coordinate there is no solid. The two half
    cross-sections have area 2 and densities 1 and 2. For each disjoint
    strip the change of variable x = 2^(n+1)t contributes a plateau of
    length 1/4 and two transition regions of length 1/8 in x. Squaring
    its amplitude gives the factor 2^(-2n(n+2)) in the sum.
    """
    if type(panels) is not int or panels <= 0:
        raise ValueError("積分区間数には正整数を指定してください")
    if type(modes) is not int or modes < 0:
        raise ValueError("モード数には非負整数を指定してください")
    # Consecutive terms have ratio 2^(-4n-7), decreasing in n. Starting
    # at n=7 even the entire omitted tail is below one tick.
    m = min(modes, 7)
    terms = [Fraction(1, 1 << (2 * n * (n + 2) + n + 3)) for n in range(m + 1)]
    upper = terms[-1] / (1 - Fraction(1, 1 << (4 * m + 7)))
    mass_scale = Box.of(sum(terms[:-1])) + Box(0, Box.of(upper).hi)
    shape = _shape_square(panels)
    # S lies in [0,1] and its mean is 1/2, so 1/4 ≤ ∫S² ≤ 1/2.
    integral = Box(max(ONE // 4, shape.lo), min(ONE // 2, shape.hi))
    return 6 * (1 + integral) * mass_scale
