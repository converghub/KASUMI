"""Shared strict swept boxes and Taylor bounds for the material lake.

The caller proves smooth branch selection on the whole swept path
before using the Taylor refinement. The swept endpoints do not use it.
"""

from dataclasses import dataclass

from .medium import ZERO, advance, ticks
from .sweep_box import Box


def inside(x, u, size):
    return len(x) == len(u) == size and all(
        b.lo < a.lo and a.hi < b.hi for a, b in zip(x, u, strict=True)
    )


def panel(x, h, coeff, rates, size):
    """Enclose the full swept step in the strict interior of a trial box."""
    span = Box(0, h.hi)
    window = x
    for _ in range(24):
        d = rates(window, coeff)
        swept = advance(x, span, d)
        if inside(swept, window, size):
            return window, advance(x, h, d)
        padding = [max(1, (h * w).mag // 8) for w in d]
        window = tuple(
            Box(a.lo - k, a.hi + k) for a, k in zip(swept, padding, strict=True)
        )
    raise ArithmeticError(
        "時間区間の包含検査に失敗しました。時間刻みを小さくしてください。"
    )


def replay(x, h, window, v, coeff, rates, size):
    if h.lo <= 0 or not inside(x, window, size):
        raise ValueError("時間刻み、または始点の包含が不正です")
    d = rates(window, coeff)
    if not inside(advance(x, Box(0, h.hi), d), window, size):
        raise ValueError("区間内で状態が検査範囲から外れる可能性があります")
    if ticks(advance(x, h, d)) != ticks(v):
        raise ValueError("終点の区間が再計算と一致しません")


@dataclass(frozen=True, slots=True)
class _Jet:
    """Real interval extension of a value and its two time derivatives."""

    value: Box
    d: Box
    dd: Box = ZERO

    def __neg__(self):
        return _Jet(-self.value, -self.d, -self.dd)

    def __add__(self, other):
        if isinstance(other, _Jet):
            return _Jet(self.value + other.value, self.d + other.d, self.dd + other.dd)
        return _Jet(self.value + other, self.d, self.dd)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if isinstance(other, _Jet):
            return _Jet(
                self.value * other.value,
                self.d * other.value + self.value * other.d,
                self.dd * other.value + 2 * self.d * other.d + self.value * other.dd,
            )
        return _Jet(self.value * other, self.d * other, self.dd * other)

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, _Jet):
            z = self.value / other.value
            d = (self.d - z * other.d) / other.value
            return _Jet(z, d, (self.dd - 2 * d * other.d - z * other.dd) / other.value)
        return _Jet(self.value / other, self.d / other, self.dd / other)

    def __pow__(self, n):
        if n != 2:
            return NotImplemented
        return _Jet(
            self.value**2,
            2 * self.value * self.d,
            2 * (self.d**2 + self.value * self.dd),
        )

    def sqrt(self):
        z = self.value.sqrt()
        d = self.d / (2 * z)
        return _Jet(z, d, (self.dd - 2 * d**2) / (2 * z))

    def positive_part(self):
        # Use the analytic extension of the compressive branch, even if the
        # coarse box straddles zero. the caller checks the branch along the solution.
        return self


def _second(state, first, coeff, rates):
    path = tuple(_Jet(x, v) for x, v in zip(state, first, strict=True))
    return tuple(w.d for w in rates(path, coeff))


def taylor(left, window, h, coeff, rates, speed):
    """Use an analytic extension valid on the exact path in the window."""
    accel = _second(window, speed, coeff, rates)
    path = tuple(_Jet(x, d, q) for x, d, q in zip(window, speed, accel, strict=True))
    third = tuple(w.dd for w in rates(path, coeff))

    first = rates(left, coeff)
    second = _second(left, first, coeff, rates)
    # Apply scalar Taylor's theorem component by component. No common
    # intermediate time is required for the different remainder values.
    return tuple(
        x + h * d + h**2 * q / 2 + h**2 * h * j / 6
        for x, d, q, j in zip(left, first, second, third, strict=True)
    )
