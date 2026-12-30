"""Exact sharp energy bounds for smooth convex caloric tables with 0 < t H < I.

All coordinates and input data are dimensionless Fractions.  At the query
the unknowns are energy u, pressure P and temperature T.  Rows 2*i and
2*i+1 are the lower and upper conditions of measurement i.  The last two
rows are the P and T axes.  Slacks are

    e + d*u + a*P + b*T - k*(P**2 + T**2)/2.

Only the two excluded endpoints use non-strict inequalities.  A positive
combination of at most three tight rows cancels both price derivatives.
See research/proofs/formal/ImpactQuadratic{Row,Dual,Ends,Extension}.lean.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
from math import lcm
from typing import NamedTuple

from .thermo_bounds import Reading, validate_rows
from .thermo_surd import Surd, quadratic_roots

_ZERO, _ONE = Q(0), Q(1)


@dataclass(frozen=True)
class Limit:
    energy: Surd
    pressure: Surd
    temperature: Surd
    weights: tuple[tuple[int, Surd], ...]


@dataclass(frozen=True)
class Capped:
    lower: Limit
    upper: Limit


class _Row(NamedTuple):
    e: Q
    d: Q
    a: Q
    b: Q
    k: Q

    def slack(self, u, p, q):
        return (
            self.e + self.d * u + self.a * p + self.b * q - self.k * (p * p + q * q) / 2
        )

    def gradient(self, p, q):
        return self.a - self.k * p, self.b - self.k * q


def _rows(data, volume, entropy, t, floor):
    for x in data:
        a, b = t * x.pressure, t * x.temperature
        delta = (a * x.pressure + b * x.temperature) / 2
        yield _Row(-x.plane(volume, entropy) - delta, _ONE, a, b, t)
        yield _Row(
            x.energy - delta, -_ONE, a + x.volume - volume, b + entropy - x.entropy, t
        )
    yield _Row(-floor[0], _ZERO, _ONE, _ZERO, _ZERO)
    yield _Row(-floor[1], _ZERO, _ZERO, _ONE, _ZERO)


def _affine(rows):
    """Project the first center onto at most two linear equalities.

    The first row has k > 0. Subtracting its equation from every other
    curved row removes the quadratic. A minimal support has full rank.
    """
    z = rows[0]
    x, y = z.a / z.k, z.b / z.k
    if len(rows) == 1:
        return x, y, _ZERO, _ZERO

    def line(w):
        if w.k:
            return w.a - z.a, w.b - z.b, z.e - w.e, z.d - w.d
        return w.a, w.b, -w.e, -w.d

    a, b, c, d = line(rows[1])
    if len(rows) == 2:
        scale = a * a + b * b
        if not scale:
            return None
        offset = (c - a * x - b * y) / scale
        return x + a * offset, y + b * offset, a * d / scale, b * d / scale
    h, i, j, k = line(rows[2])
    det = a * i - b * h
    if not det:
        return None
    return (
        (c * i - b * j) / det,
        (a * j - c * h) / det,
        (d * i - b * k) / det,
        (a * k - d * h) / det,
    )


def _det(x, y):
    return x[0] * y[1] - x[1] * y[0]


def _positive(grad):
    """Minimal strictly positive dependence. The common scale is immaterial."""
    x = grad[0]
    if len(grad) == 1:
        return (_ONE,) if x == (0, 0) else None
    y = grad[1]
    if len(grad) == 2:
        if _det(x, y):
            return None
        i = 0 if x[0] else 1
        if x[i] * y[i] < 0:
            return abs(y[i]), abs(x[i])
        return None
    z = grad[2]
    w = (_det(y, z), _det(z, x), _det(x, y))
    if all(v > 0 for v in w):
        return w
    if all(v < 0 for v in w):
        return tuple(-v for v in w)
    return None


def _solve(active, basis, sign):
    if not any(r.d == sign for r in basis):
        return None
    # Curved rows precede axes. This ordering also stabilizes the evidence.
    line = _affine(basis)
    if line is None:
        return None
    x, y, dx, dy = line
    z = basis[0]
    if not dx and not dy:
        # No mixed supports in the unscreened experiment. Stay rational.
        factors = _positive([r.gradient(x, y) for r in basis])
        if not factors or sign * sum(r.d * w for r, w in zip(basis, factors)) <= 0:
            return None
        u = -z.slack(_ZERO, x, y) / z.d
        if all(r.slack(u, x, y) >= 0 for r in active):
            return Surd(u), Surd(x), Surd(y), tuple(map(Surd, factors))
        return None
    gx, gy = z.gradient(x, y)
    a = -z.k / 2 * (dx * dx + dy * dy)
    b = z.d + gx * dx + gy * dy
    c = z.slack(_ZERO, x, y)
    for u in quadratic_roots(a, b, c):
        p, q = x + dx * u, y + dy * u
        factors = _positive([r.gradient(p, q) for r in basis])
        if not factors or sign * sum(r.d * w for r, w in zip(basis, factors)) <= 0:
            continue
        if all(r.slack(u, p, q) >= 0 for r in active):
            return u, p, q, tuple(x if type(x) is Surd else Surd(x) for x in factors)
    return None


def _integer_row(row):
    d = lcm(*(x.denominator for x in row))
    return tuple(x.numerator * (d // x.denominator) for x in row) + (d,)


def _negative(x, y, d):
    # Sign of x + y sqrt(d). A zero radicand always has y == 0 here.
    if not y:
        return x < 0
    if y > 0:
        return x < 0 and x * x > y * y * d
    return x < 0 or x * x < y * y * d


def _worst(scaled, end, only):
    """Scan all rows in one quadratic field using only integer operations."""
    u, p, q = end.energy, end.pressure, end.temperature
    if u.b:
        # sqrt(n/m) = sqrt(n*m)/m
        d = u.d.numerator * u.d.denominator
    else:
        d = 0
    pairs = [v.coefficients(d) for v in (u, p, q, -(p * p + q * q) / 2)]
    f = lcm(*(x.denominator for pair in pairs for x in pair))
    (a, b), (c, h), (i, j), (k, m) = (
        (x.numerator * (f // x.denominator), y.numerator * (f // y.denominator))
        for x, y in pairs
    )
    choice = None
    lo, hi, den = 0, 0, 1
    for index, (v, w, x, y, z, l) in enumerate(scaled):
        if only == 1 and w <= 0 or only == -1 and w > 0:
            continue
        left = v * f + w * a + x * c + y * i + z * k
        right = w * b + x * h + y * j + z * m
        if _negative(left * den - lo * l, right * den - hi * l, d):
            lo, hi, den, choice = left, right, l, index
    return choice


def _pivot(rows, previous, new, sign):
    """Solve the subproblem on at most four constraints.

    The old certificate already optimizes its support alone. After adding
    a violated row the optimum improves strictly, so every new certificate
    on this subproblem must include the added row.
    """
    support = () if previous is None else tuple(i for i, _ in previous.weights)
    active = [rows[i] for i in (*support, new)]
    for size in range(min(len(support), 2) + 1):
        for extra in combinations(support, size):
            ids = sorted((*extra, new))
            solution = _solve(active, [rows[i] for i in ids], sign)
            if solution is not None:
                u, p, q, w = solution
                return Limit(u, p, q, tuple(zip(ids, w)))
    raise ArithmeticError("曲率条件を含む部分問題の最適性を証明できませんでした。")


def _endpoint(rows, scaled, start, sign, separate=False):
    end = _pivot(rows, None, start, sign)
    while True:
        bad = _worst(scaled, end, sign if separate else 0)
        if bad is None:
            return end
        nxt = _pivot(rows, end, bad, sign)
        if sign * nxt.energy <= sign * end.energy:
            raise ArithmeticError("最適値が単調に更新されませんでした。")
        end = nxt


def _verify(data, volume, entropy, t, floor, end, sign):
    """Recompute the original (unexpanded) inequalities independently."""
    if type(end) is not Limit or any(
        type(x) is not Surd for x in (end.energy, end.pressure, end.temperature)
    ):
        raise ValueError("端点のエネルギー・圧力・温度に不正な値があります。")
    u, p, q = end.energy, end.pressure, end.temperature
    if p < floor[0] or q < floor[1]:
        raise ValueError("極限圧力・温度が指定された下限を下回っています。")
    if type(end.weights) is not tuple or not 1 <= len(end.weights) <= 3:
        raise ValueError("停留条件には 1～3 本の制約を指定してください。")

    tight = {}
    for i, x in enumerate(data):
        gx, gy = t * (x.pressure - p), t * (x.temperature - q)
        penalty = t * ((p - x.pressure) ** 2 + (q - x.temperature) ** 2) / 2
        dv, ds = x.volume - volume, entropy - x.entropy
        left, right = (
            x.plane(volume, entropy) + penalty,
            x.energy + p * dv + q * ds - penalty,
        )
        if not left <= u <= right:
            raise ValueError(f"端点が {i + 1} 点目の曲率条件に反しています。")
        if u == left:
            tight[2 * i] = (gx, gy, 1)
        if u == right:
            tight[2 * i + 1] = (gx + dv, gy + ds, -1)
    if p == floor[0]:
        tight[2 * len(data)] = (1, 0, 0)
    if q == floor[1]:
        tight[2 * len(data) + 1] = (0, 1, 0)

    previous = -1
    a, b, c = Surd(0), Surd(0), Surd(0)
    for item in end.weights:
        if type(item) is not tuple or len(item) != 2:
            raise ValueError("重みには制約番号と乗数の組を指定してください。")
        j, w = item
        if type(j) is not int or not previous < j or j not in tight:
            raise ValueError("正の乗数は等号の成り立つ制約に昇順で指定してください。")
        if type(w) is not Surd or w <= 0:
            raise ValueError("停留条件の乗数は正でなければなりません。")
        previous = j
        x, y, z = tight[j]
        a, b, c = a + w * x, b + w * y, c + w * z
    if a or b or c * sign <= 0:
        raise ValueError("停留条件または上下限の向きが一致しません。")


def _verify_pair(data, volume, entropy, t, floor, result):
    if type(result) is not Capped:
        raise ValueError("曲率条件付きの上下限証明書が必要です。")
    _verify(data, volume, entropy, t, floor, result.lower, 1)
    _verify(data, volume, entropy, t, floor, result.upper, -1)
    if result.lower.energy >= result.upper.energy:
        raise ValueError("下限は上限より小さくなければなりません。")


@dataclass(frozen=True)
class Obstruction:
    # For n sites, i*n+j is lower i plus upper j. n² and n²+1 are axes.
    weights: tuple[tuple[int, Q], ...]


class Incompatible(ValueError):
    def __init__(self, obstruction):
        super().__init__("追加した圧力・温度の条件を同時に満たす物性関数はありません。")
        self.obstruction = obstruction


def _pair(rows, n, k):
    if k >= n * n:
        return rows[k - n * n - 2]
    i, j = divmod(k, n)
    a, b = rows[2 * i], rows[2 * j + 1]
    return _Row(a.e + b.e, -_ONE, a.a + b.a, a.b + b.b, a.k + b.k)


def _width(rows):
    """Phase I only for failed searches. Never allocate a quadratic table.

    For fixed prices the upper envelope minus the lower one is the
    minimum over all lower/upper pairs. A worst pair can be found by two
    independent scans. Maximization of this width has rational bases.
    """
    n = len(rows) // 2 - 1
    pool = {0: _pair(rows, n, 0)}
    end = _pivot(pool, None, 0, -1)
    while True:
        p, q = end.pressure.a, end.temperature.a
        i = min(range(n), key=lambda k: rows[2 * k].slack(_ZERO, p, q))
        j = min(range(n), key=lambda k: rows[2 * k + 1].slack(_ZERO, p, q))
        worst = min(
            (i * n + j, n * n, n * n + 1),
            key=lambda k: _pair(rows, n, k).slack(end.energy.a, p, q),
        )
        pool[worst] = _pair(rows, n, worst)
        if pool[worst].slack(end.energy.a, p, q) >= 0:
            return end
        nxt = _pivot(pool, end, worst, -1)
        if nxt.energy >= end.energy:
            raise ArithmeticError("幅の上界が更新されませんでした。")
        end = nxt
        pool = {idx: pool[idx] for idx, _ in end.weights}


def _check_obstruction(rows, proof):
    if (
        type(proof) is not Obstruction
        or type(proof.weights) is not tuple
        or not 1 <= len(proof.weights) <= 3
    ):
        raise ValueError("矛盾の証明には 1～3 個の組が必要です。")
    n = len(rows) // 2 - 1
    previous = -1
    e = a = b = k = _ZERO
    for z in proof.weights:
        if type(z) is not tuple or len(z) != 2:
            raise ValueError("矛盾の証明に不正な重みがあります。")
        index, w = z
        if (
            type(index) is not int
            or not previous < index < n * n + 2
            or type(w) is not Q
            or w <= 0
        ):
            raise ValueError("矛盾の証明の制約番号か乗数が不正です。")
        previous = index
        c = _pair(rows, n, index)
        e += w * c.e
        a += w * c.a
        b += w * c.b
        k += w * c.k
    # Every summand would have to be strictly positive. But the sum
    # cannot exceed e + (a²+b²)/(2k), even without any coordinate bounds.
    if not k > 0 or 2 * k * e + a * a + b * b > 0:
        raise ValueError("指定された組合せは矛盾を証明していません。")


def _inputs(data, volume, entropy, t, floor):
    if type(t) is not Q or t <= 0:
        raise ValueError("曲率上限の逆数は正の有理数で指定してください。")
    if (
        type(floor) is not tuple
        or len(floor) != 2
        or any(type(x) is not Q or x < 0 for x in floor)
    ):
        raise ValueError("圧力・温度の閾値には非負の有理数を指定してください。")
    validate_rows(data, volume, entropy, curvature_time=t)


def validate_obstruction(data, volume, entropy, t, proof, *, floor):
    """Verify that the two requested strict comparisons are inconsistent."""
    _inputs(data, volume, entropy, t, floor)
    _check_obstruction(tuple(_rows(data, volume, entropy, t, floor)), proof)


def validate_capped(
    data: tuple[Reading, ...],
    volume: Q,
    entropy: Q,
    t: Q,
    result: Capped,
    *,
    floor: tuple[Q, Q] = (_ZERO, _ZERO),
) -> None:
    """Check both endpoint certificates, without invoking the search."""
    _inputs(data, volume, entropy, t, floor)
    _verify_pair(data, volume, entropy, t, floor, result)


def compute_capped(
    data: tuple[Reading, ...],
    volume: Q,
    entropy: Q,
    t: Q,
    *,
    floor: tuple[Q, Q] = (_ZERO, _ZERO),
) -> Capped:
    """Strict floors apply at the query alone. Return excluded endpoints."""
    _inputs(data, volume, entropy, t, floor)
    rows = tuple(_rows(data, volume, entropy, t, floor))
    scaled = [_integer_row(row) for row in rows]
    seed = min(
        range(len(data)),
        key=lambda i: (volume - data[i].volume) ** 2 + (entropy - data[i].entropy) ** 2,
    )
    separate = not any(floor)
    try:
        result = Capped(
            _endpoint(rows, scaled, 2 * seed, 1, separate),
            _endpoint(rows, scaled, 2 * seed + 1, -1, separate),
        )
        if result.lower.energy >= result.upper.energy:
            raise ArithmeticError("鋭い開区間を構成できませんでした。")
    except ArithmeticError:
        if separate:
            raise
        end = _width(rows)
        if end.energy > 0:
            raise
        proof = Obstruction(tuple((i, w.a) for i, w in end.weights))
        _check_obstruction(rows, proof)
        raise Incompatible(proof) from None
    _verify_pair(data, volume, entropy, t, floor, result)
    return result
