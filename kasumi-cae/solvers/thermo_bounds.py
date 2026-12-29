"""Exact lower and upper energy limits for a finite caloric table."""

from dataclasses import dataclass
from fractions import Fraction
from math import lcm
from typing import NamedTuple


@dataclass(frozen=True)
class Reading:
    volume: Fraction
    entropy: Fraction
    energy: Fraction
    pressure: Fraction
    temperature: Fraction

    def plane(self, volume: Fraction, entropy: Fraction) -> Fraction:
        return (
            self.energy
            - self.pressure * (volume - self.volume)
            + self.temperature * (entropy - self.entropy)
        )


@dataclass(frozen=True)
class Bound:
    lower: Fraction
    upper: Fraction
    price: Fraction
    thermal: Fraction
    tangent: int
    weights: tuple[tuple[int, Fraction], ...]


class _Row(NamedTuple):
    # a P + b T + c >= d H, including the two sign rows with d = 0.
    a: int
    b: int
    c: int
    d: int
    index: int


def _scale(x, y, z):
    d = lcm(x.denominator, y.denominator, z.denominator)
    return (
        x.numerator * (d // x.denominator),
        y.numerator * (d // y.denominator),
        z.numerator * (d // z.denominator),
        d,
    )


def _prepare(rows, volume, entropy, *, allow_known=False, curvature_time=None):
    if curvature_time is not None and (
        type(curvature_time) is not Fraction or curvature_time <= 0
    ):
        raise ValueError("曲率上限の逆数は正の有理数で指定してください。")
    if type(rows) is not tuple or not rows:
        raise ValueError("物性表には 1 点以上の測定値をタプルで指定してください。")
    if type(volume) is not Fraction or type(entropy) is not Fraction or volume <= 0:
        raise ValueError("評価点は有理数で指定し、比体積は正にしてください。")

    seen = set()
    shifted = []
    costs = []
    scaled = []
    planes = []
    for i, r in enumerate(rows):
        if type(r) is not Reading or any(
            type(q) is not Fraction
            for q in (r.volume, r.entropy, r.energy, r.pressure, r.temperature)
        ):
            raise ValueError(
                f"物性表の {i + 1} 点目は全項目を有理数で指定してください。"
            )
        if r.volume <= 0 or r.pressure <= 0 or r.temperature <= 0:
            raise ValueError(
                f"物性表の {i + 1} 点目の比体積・圧力・温度は正にしてください。"
            )
        site = r.volume, r.entropy
        if site in seen:
            raise ValueError(f"物性表の {i + 1} 点目は既存の測定点と重複しています。")
        if not allow_known and site == (volume, entropy):
            raise ValueError(f"評価点が物性表の {i + 1} 点目と一致しています。")
        seen.add(site)
        scaled.append(
            _Row(*_scale(r.volume - volume, entropy - r.entropy, r.energy), i)
        )
        planes.append(r.plane(volume, entropy))
        if curvature_time is not None:
            # Subtract t*gradient at each site. Tangent gaps in these
            # coordinates are original gaps minus t |Δgradient|²/2.
            shift = curvature_time * (r.pressure**2 + r.temperature**2) / 2
            shifted.append(
                _Row(
                    *_scale(
                        r.volume - volume + curvature_time * r.pressure,
                        entropy - r.entropy + curvature_time * r.temperature,
                        r.energy - shift,
                    ),
                    i,
                )
            )
            costs.append(planes[-1] + shift)

    # Move each plane to the query once. Clearing denominators on both sides
    # leaves one integer dot product per ordered pair of different sites.
    for i, r in enumerate(rows):
        p, t, h, d = _scale(r.pressure, r.temperature, (costs or planes)[i])
        for a, b, c, mass, j in shifted or scaled:
            if i != j and a * p + b * t + c * d <= mass * h:
                if curvature_time is not None:
                    raise ValueError(
                        f"物性表の {i + 1} 点目から {j + 1} 点目への支持平面と曲率上限が両立しません。"
                    )
                raise ValueError(
                    f"物性表の {i + 1} 点目の支持平面が {j + 1} 点目のエネルギー以上です。"
                )
    return scaled, planes


def validate_rows(rows, volume, entropy, *, allow_known=False, curvature_time=None):
    """Check sites and all ordered pairs. A measured query requires opt-in."""
    _prepare(
        rows, volume, entropy, allow_known=allow_known, curvature_time=curvature_time
    )


def _check_bound(rows, volume, entropy, planes, bound, floor=(0, 0)):
    if type(bound) is not Bound or any(
        type(q) is not Fraction
        for q in (bound.lower, bound.upper, bound.price, bound.thermal)
    ):
        raise ValueError("上下限と支持価格は有理数で指定してください。")
    i = bound.tangent
    if type(i) is not int or not 0 <= i < len(rows):
        raise ValueError("下限の支持点番号が不正です。")
    if not any(floor) and bound.lower >= bound.upper:
        raise ValueError("下限は上限より小さくなければなりません。")
    if planes[i] != bound.lower or any(h > bound.lower for h in planes):
        raise ValueError("下限が支持平面の最大値または指定した支持点と一致しません。")
    if bound.price < floor[0] or bound.thermal < floor[1]:
        raise ValueError("支持価格が圧力または温度の閾値を下回っています。")
    for i, r in enumerate(rows):
        if bound.upper > (
            r.energy
            + bound.price * (r.volume - volume)
            + bound.thermal * (entropy - r.entropy)
        ):
            raise ValueError(f"支持価格が物性表の {i + 1} 点目で上限を保証しません。")

    if type(bound.weights) is not tuple or not 1 <= len(bound.weights) <= 3:
        raise ValueError("上限の重みは 1～3 点のタプルで指定してください。")
    previous = -1
    total = dv = ds = energy = Fraction(0)
    for entry in bound.weights:
        if type(entry) is not tuple or len(entry) != 2:
            raise ValueError("重みには測定点番号と有理数の組を指定してください。")
        j, w = entry
        if type(j) is not int or not previous < j < len(rows):
            raise ValueError(
                "重みの測定点番号は表の範囲内で重複なく昇順にしてください。"
            )
        if type(w) is not Fraction or w <= 0:
            raise ValueError("各重みは正の有理数で指定してください。")
        previous = j
        total += w
        dv += w * (rows[j].volume - volume)
        ds += w * (entropy - rows[j].entropy)
        energy += w * rows[j].energy
    energy += floor[0] * dv + floor[1] * ds
    if total != 1 or dv > 0 or ds > 0 or energy != bound.upper:
        raise ValueError(
            "重みの合計・比体積・エントロピー・エネルギーが上限の条件を満たしません。"
        )


def validate(
    rows: tuple[Reading, ...], volume: Fraction, entropy: Fraction, bound: Bound
) -> None:
    """Check every table and certificate condition without running the optimizer."""
    _, planes = _prepare(rows, volume, entropy)
    _check_bound(rows, volume, entropy, planes, bound)


class _Cut(NamedTuple):
    upper: Fraction
    factors: tuple[tuple[_Row, int], ...]


def _consider(best, factors):
    # The positive factors cancel both slope columns. Only physical rows
    # contribute mass, and each physical row has its own scale d.
    cost = sum(r.c * k for r, k in factors)
    mass = sum(r.d * k for r, k in factors)
    if best is None or cost * best.upper.denominator < mass * best.upper.numerator:
        return _Cut(Fraction(cost, mass), factors)
    return best


def _extend(active, best, new):
    """Check only the positive two- and three-row relations containing new."""
    left, right = [], []
    for r in active:
        det = new.a * r.b - new.b * r.a
        if det > 0:
            left.append((r, det))
        elif det < 0:
            right.append((r, -det))
        else:
            dot = new.a * r.a + new.b * r.b
            if dot < 0:
                best = _consider(best, ((r, -dot), (new, r.a**2 + r.b**2)))
    for i, ki in left:
        for j, jk in right:
            ij = i.a * j.b - i.b * j.a
            if ij > 0:
                best = _consider(best, ((i, jk), (j, ki), (new, ij)))
    active.append(new)
    return best


def _seed(scaled):
    direct = [r for r in scaled if r.a <= 0 and r.b <= 0]
    if direct:
        return (min(direct, key=lambda r: Fraction(r.c, r.d)),)

    # Otherwise a cover must mix a < 0 < b with b < 0 < a. A positive
    # combination reaches the closed negative quadrant exactly when the
    # product of the two best exchange ratios is at least one.
    x = max(
        (r for r in scaled if r.a < 0), key=lambda r: Fraction(-r.a, r.b), default=None
    )
    y = max(
        (r for r in scaled if r.b < 0), key=lambda r: Fraction(-r.b, r.a), default=None
    )
    if x is None or y is None or x.a * y.b < x.b * y.a:
        raise ValueError(
            "この評価点ではエネルギーに有限の上限がありません（上に非有界）。"
        )
    return x, y


def _prices(active, cut):
    # Every row in an optimal positive relation is tight. A triple
    # determines both prices. An opposite pair leaves one free coordinate.
    x, y = (r for r, _ in cut.factors[:2])
    h = cut.upper
    rhs = x.d * h - x.c
    if len(cut.factors) == 3:
        det = x.a * y.b - x.b * y.a
        other = y.d * h - y.c
        return (rhs * y.b - other * x.b) / det, (other * x.a - rhs * y.a) / det

    zero = Fraction(0)
    if x.a:
        p, t = rhs / x.a, zero
        dp, dt = Fraction(-x.b, x.a), Fraction(1)
    else:
        p, t = zero, rhs / x.b
        dp, dt = Fraction(1), zero

    lo, hi = zero, None
    for r in active:
        slope = r.a * dp + r.b * dt
        gap = r.d * h - r.c - r.a * p - r.b * t
        if slope > 0:
            lo = max(lo, gap / slope)
        elif slope < 0:
            limit = gap / slope
            hi = limit if hi is None else min(hi, limit)
        elif gap > 0:
            raise ValueError("平行な支持価格の条件が矛盾しています。")
    if hi is not None and lo > hi:
        raise ValueError("支持価格の許容範囲が空です。")
    return p + lo * dp, t + lo * dt


def _upper(scaled):
    active = [_Row(1, 0, 0, 0, -1), _Row(0, 1, 0, 0, -2)]
    pending = {r.index: r for r in scaled}
    best = None
    for r in _seed(scaled):
        best = _extend(active, best, pending.pop(r.index))
    if best is None:
        raise ValueError("初期の上限を計算できませんでした。")

    while True:
        price, thermal = _prices(active, best)
        p, t, h, d = _scale(price, thermal, best.upper)
        worst, gap, scale = None, 0, 1
        for r in pending.values():
            delta = r.d * h - r.c * d - r.a * p - r.b * t
            if delta * scale > gap * r.d:
                worst, gap, scale = r, delta, r.d
        if worst is None:
            break
        best = _extend(active, best, pending.pop(worst.index))

    mass = sum(r.d * k for r, k in best.factors)
    weights = tuple(
        sorted((r.index, Fraction(r.d * k, mass)) for r, k in best.factors if r.d)
    )
    return best.upper, price, thermal, weights


def compute(rows: tuple[Reading, ...], volume: Fraction, entropy: Fraction) -> Bound:
    """Compute and check the two open endpoints and a sparse certificate."""
    scaled, planes = _prepare(rows, volume, entropy)
    tangent = max(range(len(rows)), key=planes.__getitem__)
    upper, price, thermal, weights = _upper(scaled)
    bound = Bound(planes[tangent], upper, price, thermal, tangent, weights)
    _check_bound(rows, volume, entropy, planes, bound)
    return bound


def _validate_floor(floor):
    if (
        type(floor) is not tuple
        or len(floor) != 2
        or any(type(x) is not Fraction or x < 0 for x in floor)
    ):
        raise ValueError("圧力・温度の閾値には非負の有理数を指定してください。")


def validate_floor(rows, volume, entropy, bound, *, floor):
    """Allow a touching or reversed pair as a certificate of impossibility."""
    _validate_floor(floor)
    _, planes = _prepare(rows, volume, entropy)
    _check_bound(rows, volume, entropy, planes, bound, floor)


def compute_floor(rows, volume, entropy, *, floor) -> Bound:
    """Strict thresholds at the query. Feasible exactly when lower < upper."""
    _validate_floor(floor)
    if not any(floor):
        return compute(rows, volume, entropy)
    _, planes = _prepare(rows, volume, entropy)
    p, q = floor
    scaled = []
    for i, r in enumerate(rows):
        a, b = r.volume - volume, entropy - r.entropy
        scaled.append(_Row(*_scale(a, b, r.energy + p * a + q * b), i))
    tangent = max(range(len(rows)), key=planes.__getitem__)
    high, dp, dq, weights = _upper(scaled)
    bound = Bound(planes[tangent], high, p + dp, q + dq, tangent, weights)
    _check_bound(rows, volume, entropy, planes, bound, floor)
    return bound
