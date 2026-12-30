"""Exact real quadratic numbers for the caloric solver.

An irrational value keeps its input radicand. Arithmetic changes basis only
when needed, and comparisons work even across different quadratic fields.
"""

from dataclasses import dataclass
from fractions import Fraction
from functools import total_ordering
from math import isqrt

_ZERO = Fraction(0)


def _rational(x):
    if type(x) is Fraction:
        return x
    if type(x) is int:
        return Fraction(x)
    raise TypeError("有理数は整数または Fraction で指定してください。")


def _radicand(d):
    d = _rational(d)
    if d < 0:
        raise ValueError("根号内の値は非負でなければなりません。")
    return d


def _sqrt(d):
    """A reduced fraction is a square exactly when both parts are squares."""
    p = isqrt(d.numerator)
    if p * p != d.numerator:
        return None
    q = isqrt(d.denominator)
    return Fraction(p, q) if q * q == d.denominator else None


def _sign(x):
    n = x.numerator
    return (n > 0) - (n < 0)


def _sign_surd(a, b, d):
    """Sign of a + b sqrt(d), with d positive whenever b is nonzero."""
    left, right = _sign(a), _sign(b)
    if not right or left == right:
        return left
    if not left:
        return right
    return left * _sign(a * a - b * b * d)


@total_ordering
@dataclass(frozen=True, eq=False, init=False)
class Surd:
    """The exact value a + b sqrt(d), with b = d = 0 for rationals."""

    __slots__ = ("a", "b", "d")
    __hash__ = None

    a: Fraction
    b: Fraction
    d: Fraction

    def __new__(cls, a, b=0, d=0):
        a, b, d = _rational(a), _rational(b), _radicand(d)
        if b:
            root = _sqrt(d)
            if root is not None:
                a, b = a + b * root, _ZERO
        return cls._from_field(a, b, d)

    @classmethod
    def _from_field(cls, a, b, d):
        """Reuse a checked basis, dropping it if the radical term cancels."""
        x = object.__new__(cls)
        object.__setattr__(x, "a", a)
        object.__setattr__(x, "b", b)
        object.__setattr__(x, "d", d if b else _ZERO)
        return x

    def coefficients(self, d) -> tuple[Fraction, Fraction]:
        """Return rational coefficients in the basis 1, sqrt(d) if possible."""
        d = _radicand(d)
        if not self.b or d == self.d:
            return self.a, self.b
        ratio = _sqrt(self.d / d) if d else None
        if ratio is None:
            raise ValueError("指定した根号で有理係数の形に変換できません。")
        return self.a, self.b * ratio

    def _align(self, other):
        """Return the right operand's coefficients and our common radicand."""
        if type(other) is Surd:
            if not self.d or not other.d or self.d == other.d:
                return other.a, other.b, self.d or other.d
            c, e = other.coefficients(self.d)
            return c, e, self.d
        return _rational(other), _ZERO, self.d

    def __add__(self, other):
        c, e, d = self._align(other)
        return self._from_field(self.a + c, self.b + e, d)

    __radd__ = __add__

    def __sub__(self, other):
        c, e, d = self._align(other)
        return self._from_field(self.a - c, self.b - e, d)

    def __rsub__(self, other):
        return self._from_field(_rational(other) - self.a, -self.b, self.d)

    def __mul__(self, other):
        c, e, d = self._align(other)
        if not e:
            return self._from_field(self.a * c, self.b * c, d)
        if not self.b:
            return self._from_field(self.a * c, self.a * e, d)
        return self._from_field(self.a * c + self.b * e * d, self.a * e + self.b * c, d)

    __rmul__ = __mul__

    def __truediv__(self, other):
        c, e, d = self._align(other)
        if not e:
            if not c:
                raise ZeroDivisionError("ゼロでは割れません。")
            return self._from_field(self.a / c, self.b / c, d)
        # A nonzero irrational denominator has a nonzero rational norm.
        norm = c * c - e * e * d
        return self._from_field(
            (self.a * c - self.b * e * d) / norm,
            (self.b * c - self.a * e) / norm,
            d,
        )

    def __rtruediv__(self, other):
        return Surd(other) / self

    def __pow__(self, exponent):
        if type(exponent) is not int:
            raise TypeError("指数は整数で指定してください。")
        if not exponent:
            return Surd(1)
        if not self.b:
            return Surd(self.a**exponent)
        base = 1 / self if exponent < 0 else self
        n = abs(exponent)
        result = base
        for bit in range(n.bit_length() - 2, -1, -1):
            result *= result
            if n & (1 << bit):
                result *= base
        return result

    def __neg__(self):
        return self._from_field(-self.a, -self.b, self.d)

    def __abs__(self):
        return -self if self < 0 else self

    def __bool__(self):
        return bool(self.a or self.b)

    def _compare(self, other):
        if type(other) is not Surd:
            return _sign_surd(self.a - _rational(other), self.b, self.d)
        a, b, d = self.a - other.a, self.b, self.d
        e, f = other.b, other.d
        if d == f:
            return _sign_surd(a, b - e, d)
        if not e:
            return _sign_surd(a, b, d)
        if not b:
            return _sign_surd(a, -e, f)

        # Compare L = a + b sqrt(d) and R = e sqrt(f). Squaring preserves
        # order for two positives and reverses it for two negatives.
        left, right = _sign_surd(a, b, d), _sign(e)
        if left != right:
            return -right
        return left * _sign_surd(a * a + b * b * d - e * e * f, 2 * a * b, d)

    def __lt__(self, other):
        return self._compare(other) < 0

    def __eq__(self, other):
        if type(other) is Surd:
            # Two signed radicals with rational squares cannot differ by
            # a nonzero rational unless both radicals are rational.
            if self.a != other.a:
                return False
            if self.d == other.d:
                return self.b == other.b
            return self._compare(other) == 0
        if type(other) in (int, Fraction):
            return not self.b and self.a == other
        return NotImplemented

    def bracket(self, digits=12) -> tuple[Fraction, Fraction]:
        """Adjacent outward decimal grid points, equal for an exact hit."""
        if type(digits) is not int:
            raise TypeError("桁数は整数で指定してください。")
        if not 0 <= digits <= 1000:
            raise ValueError("桁数は 0～1000 の範囲で指定してください。")
        scale = 10**digits
        p, q = self.a.numerator * scale, self.a.denominator
        if not self.b:
            return Fraction(p // q, scale), Fraction(-(-p // q), scale)

        # scale * x = (p + sign(b) sqrt(t)) / q. The square root is
        # irrational, so its floor is k and the floor of its negative -k-1.
        t = (self.b * scale * q) ** 2 * self.d
        k = isqrt(t.numerator // t.denominator)
        lower = (p + (k if self.b > 0 else -k - 1)) // q
        return Fraction(lower, scale), Fraction(lower + 1, scale)


def quadratic_roots(a, b, c) -> tuple[Surd, ...]:
    """Distinct real roots of a x² + b x + c in increasing order."""
    a, b, c = map(_rational, (a, b, c))
    if not a:
        if b:
            return (Surd(-c / b),)
        if c:
            return ()
        raise ValueError("恒等的にゼロの方程式には無限に解があります。")
    delta = b * b - 4 * a * c
    if delta < 0:
        return ()
    center = -b / (2 * a)
    if not delta:
        return (Surd(center),)
    radius = 1 / (2 * abs(a))
    return Surd(center, -radius, delta), Surd(center, radius, delta)


def basis(x):
    """Move a rational radicand to an integer. No factorization is needed."""
    d = x.d.numerator * x.d.denominator
    # Cosmetic reductions keep common small examples readable.
    if d:
        for i in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
            while not d % (i * i):
                d //= i * i
    return d


def rate_bracket(x, flux_squared, digits):
    """Outward grid bracket of x sqrt(m²) even in a degree-four extension."""
    square = (x * x * flux_squared) * 10 ** (2 * digits)
    n = isqrt(square.bracket(0)[0].numerator)
    scale = 10**digits
    a, b = Fraction(n, scale), Fraction(n + int(square != n * n), scale)
    return (-b, -a) if x < 0 else (a, b)
