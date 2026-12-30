"""Closed real enclosures for the impact solver, using only the Python stdlib.

Inputs are exact integers or Fractions. Basic arithmetic takes rational
extrema on the input rectangle. Long *non-point* results are compressed
outwards to a relative binary grid. The precision is a working precision,
not a promise of relative accuracy after cancellation or repeated use of
the same uncertain quantity. In particular x*x treats its two inputs as
independent, whereas x**2 accounts for the shared input.

Square roots use integer comparisons. Tangent inequalities tightly
enclose exp near zero and log near unity. Otherwise we rely on Python
3.12 decimal's correctly rounded exp and ln (nearest, ties to even). We
first enclose the argument by directed division, apply the monotone
function and take one representable step outwards before conversion to
Fraction. This does not assume correctly rounded general Decimal powers.

To bound resource use we reject endpoints whose reduced numerator or
denominator exceeds 8192 bits, oversized exact integer powers, and exp
arguments outside [-4096, 4096]. No overflow is silently saturated.
"""

from contextlib import contextmanager
from contextvars import ContextVar
from dataclasses import dataclass
from decimal import (
    ROUND_CEILING,
    ROUND_FLOOR,
    ROUND_HALF_EVEN,
    Clamped,
    Context,
    Decimal,
    DivisionByZero,
    InvalidOperation,
    Overflow,
    Subnormal,
    Underflow,
)
from fractions import Fraction
from math import isqrt

_BITS = ContextVar("impact_precision", default=192)
_LIMIT = 8192
_MISSING = object()


@contextmanager
def precision(bits):
    """Temporarily set the working precision in this thread or async task."""
    if type(bits) is not int or not 80 <= bits <= 1024:
        raise ValueError("区間計算の精度は 80～1024 ビットの整数で指定してください。")
    token = _BITS.set(bits)
    try:
        yield
    finally:
        _BITS.reset(token)


def _size(q):
    return max(q.numerator.bit_length(), q.denominator.bit_length())


def _rational(value):
    if type(value) is int:
        value = Fraction(value)
    if type(value) is not Fraction:
        raise ValueError("区間端点は整数または Fraction で指定してください。")
    if _size(value) > _LIMIT:
        raise OverflowError("区間端点の分子または分母が大きすぎます。")
    return value


def _scale(q, degree=1):
    """A positive rational a/b scaling |q|**(1/degree) to ~bits+16 bits."""
    order = q.denominator.bit_length() - q.numerator.bit_length()
    shift = _BITS.get() + 16 + order // degree
    return 1 << max(shift, 0), 1 << max(-shift, 0)


def _binary_bound(q, upper):
    a, b = _scale(q)
    sign = -1 if upper else 1
    # Python // rounds towards -infinity, so ceil(t) = -floor(-t).
    k = (sign * q.numerator * a) // (q.denominator * b)
    return Fraction(sign * k * b, a)


def _result(lo, hi):
    # Keep exact point arithmetic and avoid denominator growth in long
    # expressions involving already nontrivial enclosures.
    if lo != hi:
        limit = 2 * _BITS.get() + 64
        # For very small values the relative grid can require *more*
        # denominator bits than the original rational. Keep those exact.
        if _size(lo) > limit and lo.numerator.bit_length() > _BITS.get() + 16:
            lo = _binary_bound(lo, False)
        if _size(hi) > limit and hi.numerator.bit_length() > _BITS.get() + 16:
            hi = _binary_bound(hi, True)
    return I(lo, hi)


def _sqrt(q, upper):
    n, d = q.numerator, q.denominator
    u, v = isqrt(n), isqrt(d)
    if u * u == n and v * v == d:
        return Fraction(u, v)
    # floor(sqrt(t)) == isqrt(floor(t)) for all t >= 0.
    a, b = _scale(q, 2)
    k = isqrt((n * a * a) // (d * b * b))
    return Fraction((k + upper) * b, a)


def shifted_root(a, b):
    """Enclose an exact compression cut a+√b in one rounding operation.

    The coefficients are internal rational expressions, already formed by
    the cut comparator. Only the translated endpoints are interval data.
    Apply the regular precision and endpoint limits to the final bounds.
    """
    if b < 0:
        raise ValueError("圧縮境界の平方根には非負の値が必要です。")
    return _result(a + _sqrt(b, False), a + _sqrt(b, True))


def _transcendental(q, upper, *, log):
    bits = _BITS.get()
    if log:
        if q == 1:
            return Fraction(0)
        # Near 1 the argument conversion otherwise loses significant bits
        # of log(q). Budget for the leading zeros of |q - 1|.
        gap = abs(q.numerator - q.denominator)
        lost = max(0, q.denominator.bit_length() - gap.bit_length())
        if lost > bits + 16:
            # Apply ln(t) <= t - 1 at t = q and t = 1/q. The gap
            # (q - 1)^2/q is already tiny relative to |ln(q)|.
            return q - 1 if upper else 1 - 1 / q
        bits += lost
    else:
        if not q:
            return Fraction(1)
        if abs(q) > 4096:
            raise OverflowError("指数関数の引数が計算範囲を超えました。")
        lost = q.denominator.bit_length() - q.numerator.bit_length()
        if lost > bits + 16 and _size(q) < _LIMIT:
            # Applying 1 + t <= exp(t) at t = q and t = -q preserves
            # the sign and relative accuracy of exp(q) - 1 for tiny q.
            return 1 / (1 - q) if upper else 1 + q

    # 0.302 > log10(2). Extra digits cover the binary guard bits and
    # exp's sensitivity to an absolute perturbation of its input.
    # Each endpoint gets a private context, independent of ambient flags,
    # traps, rounding, precision and exponent limits.
    ctx = Context(
        prec=bits * 302 // 1000 + 16,
        rounding=ROUND_CEILING if upper else ROUND_FLOOR,
        Emin=-4096,
        Emax=4096,
        clamp=0,
        flags=[],
        traps=[
            Clamped,
            InvalidOperation,
            DivisionByZero,
            Overflow,
            Underflow,
            Subnormal,
        ],
    )
    x = ctx.divide(Decimal(q.numerator), Decimal(q.denominator))
    ctx.rounding = ROUND_HALF_EVEN
    y = ctx.ln(x) if log else ctx.exp(x)
    outer = ctx.next_plus(y) if upper else ctx.next_minus(y)
    return _binary_bound(Fraction(outer), upper)


def _integer_power(q, n):
    # At least one component of q**n needs >= 1 + |n|*(size-1) bits.
    # Bound allocations *before* exponentiation, including negative powers.
    if abs(n) * (_size(q) - 1) >= _LIMIT:
        raise OverflowError("整数乗の結果が大きすぎます。")
    return q**n


def _interval(value):
    return value if isinstance(value, I) else I(value)


@dataclass(frozen=True, slots=True, init=False)
class I:
    """A finite, nonempty interval. I(x) denotes the point [x, x]."""

    lo: Fraction
    hi: Fraction

    def __init__(self, lo, hi=_MISSING):
        lo = _rational(lo)
        hi = lo if hi is _MISSING else _rational(hi)
        if lo > hi:
            raise ValueError("区間の下限が上限を超えています。")
        object.__setattr__(self, "lo", lo)
        object.__setattr__(self, "hi", hi)

    @property
    def mid(self):
        return (self.lo + self.hi) / 2

    @property
    def width(self):
        return self.hi - self.lo

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __abs__(self):
        if self.lo >= 0:
            return self
        if self.hi <= 0:
            return -self
        return I(0, max(-self.lo, self.hi))

    def __add__(self, other):
        other = _interval(other)
        return _result(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __sub__(self, other):
        other = _interval(other)
        return _result(self.lo - other.hi, self.hi - other.lo)

    def __rsub__(self, other):
        return _interval(other) - self

    def __mul__(self, other):
        other = _interval(other)
        if self.lo == self.hi and other.lo == other.hi:
            return I(self.lo * other.lo)
        products = (
            self.lo * other.lo,
            self.lo * other.hi,
            self.hi * other.lo,
            self.hi * other.hi,
        )
        return _result(min(products), max(products))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = _interval(other)
        if other.lo <= 0 <= other.hi:
            raise ZeroDivisionError("分母の区間にゼロが含まれています。")
        return self * I(1 / other.hi, 1 / other.lo)

    def __rtruediv__(self, other):
        return _interval(other) / self

    def __pow__(self, exponent):
        """Integer powers use x**0 = 1. Real powers use exp(y log x)."""
        y = _interval(exponent)
        if y.lo == y.hi:
            if y.lo.denominator == 1:
                n = y.lo.numerator
                if n < 0 and self.lo <= 0 <= self.hi:
                    raise ZeroDivisionError("ゼロを含む区間の負の整数乗はできません。")
                a = _integer_power(self.lo, n)
                if self.lo == self.hi:
                    return I(a)
                b = _integer_power(self.hi, n)
                if n > 0 and n % 2 == 0 and self.lo <= 0 <= self.hi:
                    return _result(Fraction(0), max(a, b))
                return _result(min(a, b), max(a, b))
            if y.lo == Fraction(1, 2):
                return self.sqrt()
            if y.lo == Fraction(-1, 2):
                return 1 / self.sqrt()
        return (self.log() * y).exp()

    def __rpow__(self, base):
        return _interval(base) ** self

    def outward(self):
        """Compress both endpoints onto the working grid, including points.

        Use explicitly inside long power recurrences. An intermediate
        point can otherwise grow past the rational limit before the
        next operation produces a nontrivial enclosure.
        """
        return I(_binary_bound(self.lo, False), _binary_bound(self.hi, True))

    def sqrt(self):
        if self.lo < 0:
            raise ValueError("平方根には非負の区間が必要です。")
        return I(_sqrt(self.lo, False), _sqrt(self.hi, True))

    def log(self):
        if self.lo <= 0:
            raise ValueError("対数には正の区間が必要です。")
        return I(
            _transcendental(self.lo, False, log=True),
            _transcendental(self.hi, True, log=True),
        )

    def exp(self):
        return I(
            _transcendental(self.lo, False, log=False),
            _transcendental(self.hi, True, log=False),
        )
