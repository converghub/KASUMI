"""Outward-rounded real intervals on a fixed grid of 2**-112.

Only the constructor and point() take integer ticks. Arithmetic with an
integer and of() both use real units. Floating point is for display only.
"""

from fractions import Fraction
from math import isqrt

BITS = 112
ONE = 1 << BITS


def icbrt(x: int) -> int:
    """Floor cube root. Integer Newton iterates decrease from above."""
    if type(x) is not int:
        raise TypeError("cube root requires an integer")
    if x < 0:
        raise ValueError("cube root requires a nonnegative input")
    if x < 2:
        return x
    a = 1 << ((x.bit_length() + 2) // 3)
    while True:
        b = (2 * a + x // (a * a)) // 3
        if b >= a:
            return a
        a = b


def _quotient(lo, hi, left, right):
    """Ticks divided by ticks, enclosing the entire quotient in ticks."""
    if left <= 0 <= right:
        raise ZeroDivisionError("interval denominator contains zero")
    if right < 0:
        lo, hi, left, right = -hi, -lo, -right, -left
    lower = (lo << BITS) // (right if lo >= 0 else left)
    upper = -((-hi << BITS) // (left if hi >= 0 else right))
    return Box(lower, upper)


class Box:
    """A nonempty closed interval. Endpoints and radii are integer ticks."""

    __slots__ = ("hi", "lo")

    def __new__(cls, lo: int, hi: int):
        if type(lo) is not int or type(hi) is not int:
            raise TypeError("tick endpoints must be integers")
        if lo > hi:
            raise ValueError("reversed interval")
        obj = object.__new__(cls)
        object.__setattr__(obj, "lo", lo)
        object.__setattr__(obj, "hi", hi)
        return obj

    def __setattr__(self, name, value):
        raise AttributeError("immutable interval")

    def __delattr__(self, name):
        raise AttributeError("immutable interval")

    @staticmethod
    def point(ticks: int):
        return Box(ticks, ticks)

    @staticmethod
    def of(value):
        if type(value) is int:
            return Box.point(value << BITS)
        if type(value) is Fraction:
            n, d = value.numerator << BITS, value.denominator
            return Box(n // d, -(-n // d))
        raise TypeError("use int or Fraction for a real value")

    @property
    def mid(self):
        return (self.lo + self.hi) >> 1

    @property
    def rad(self):
        return (self.hi - self.lo + 1) >> 1

    @property
    def mag(self):
        return max(-self.lo, self.hi)

    def float(self):
        return self.mid / ONE

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __add__(self, other):
        if type(other) is Box:
            return Box(self.lo + other.lo, self.hi + other.hi)
        if type(other) is int:
            ticks = other << BITS
            return Box(self.lo + ticks, self.hi + ticks)
        return NotImplemented

    __radd__ = __add__

    def __sub__(self, other):
        if type(other) is Box:
            return Box(self.lo - other.hi, self.hi - other.lo)
        if type(other) is int:
            ticks = other << BITS
            return Box(self.lo - ticks, self.hi - ticks)
        return NotImplemented

    def __rsub__(self, other):
        if type(other) is int:
            ticks = other << BITS
            return Box(ticks - self.hi, ticks - self.lo)
        return NotImplemented

    def __mul__(self, other):
        if type(other) is int:
            if other < 0:
                return Box(self.hi * other, self.lo * other)
            return Box(self.lo * other, self.hi * other)
        if type(other) is not Box:
            return NotImplemented
        a, b, c, d = self.lo, self.hi, other.lo, other.hi
        if a >= 0:
            lower, upper = a * c if c >= 0 else b * c, b * d if d >= 0 else a * d
        elif b <= 0:
            lower, upper = a * d if d >= 0 else b * d, b * c if c >= 0 else a * c
        elif c >= 0:
            lower, upper = a * d, b * d
        elif d <= 0:
            lower, upper = b * c, a * c
        else:
            lower, upper = min(a * d, b * c), max(a * c, b * d)
        return Box(lower >> BITS, -(-upper >> BITS))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if type(other) is Box:
            return _quotient(self.lo, self.hi, other.lo, other.hi)
        if type(other) is int:
            if other < 0:
                return Box(self.hi // other, -(-self.lo // other))
            return Box(self.lo // other, -(-self.hi // other))
        return NotImplemented

    def __rtruediv__(self, other):
        if type(other) is int:
            ticks = other << BITS
            return _quotient(ticks, ticks, self.lo, self.hi)
        return NotImplemented

    def __pow__(self, exponent):
        if type(exponent) is not int or exponent != 2:
            return NotImplemented
        return self.square()

    def square(self):
        a, b = self.lo, self.hi
        lower = max(a, -b, 0)
        upper = max(-a, b)
        return Box(lower * lower >> BITS, -(-(upper * upper) >> BITS))

    def positive_part(self):
        if self.lo >= 0:
            return self
        return Box(0, max(0, self.hi))

    def sqrt(self):
        a, b = self.lo << BITS, self.hi << BITS
        lower = isqrt(a)
        upper = lower if a == b else isqrt(b)
        return Box(lower, upper + (upper * upper != b))

    def cbrt(self):
        a, b = self.lo << (2 * BITS), self.hi << (2 * BITS)
        lower = icbrt(a)
        upper = lower if a == b else icbrt(b)
        return Box(lower, upper + (upper * upper * upper != b))
