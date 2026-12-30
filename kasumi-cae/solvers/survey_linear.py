"""Exact feasibility and linear optimization in the nonnegative orthant.

A single artificial column gives an initial feasible basis. Bland's rule
handles degenerate pivots in both phases. Certificates are verified against
the original inequalities, independently of the tableau.
"""

from fractions import Fraction as Q


class UnboundedError(ArithmeticError):
    """A feasible direction makes at least one requested maximum infinite."""


def dot(x, y):
    return sum((a * b for a, b in zip(x, y, strict=True)), Q(0))


def _subtract(row, factor, pivot):
    for k, value in enumerate(pivot):
        if value:
            row[k] -= factor * value


def _pivot(table, basis, i, j):
    row = table[i]
    v = row[j]
    scaled = [x / v for x in row]
    for k, other in enumerate(table):
        if k != i and (factor := other[j]):
            _subtract(other, factor, scaled)
    table[i] = scaled
    basis[i] = j


def _maximize(table, basis, *, phase_one=False):
    """Return an improving column with no leaving row, or None at optimum."""
    while not phase_one or table[-1][-1] < 0:
        enter = next((j for j, v in enumerate(table[-1][:-1]) if v < 0), None)
        if enter is None:
            return None
        choices = (
            (table[i][-1] / table[i][enter], column, i)
            for i, column in enumerate(basis)
            if table[i][enter] > 0
        )
        leaving = min(choices, default=None)
        if leaving is None:
            return enter
        _pivot(table, basis, leaving[2], enter)
    return None


def _phase_one(A, b):
    """Return a feasible tableau and basis, or None and a separator."""
    n = len(A[0])
    m = len(A)
    basis = list(range(n, n + m))
    worst = min(range(m), key=b.__getitem__)
    table = [
        [*map(Q, a), *(Q(i == j) for j in range(m)), Q(rhs)]
        for i, (a, rhs) in enumerate(zip(A, b, strict=True))
    ]
    if b[worst] >= 0:
        return table, basis

    # Each equation is Ax+s-t=b. Start with x=0 and t=-min b, so
    # every slack is nonnegative. The last equation is value+t=0.
    for row in table:
        row.insert(-1, Q(-1))
    table.append([Q(0)] * (n + m) + [Q(1), Q(0)])
    _pivot(table, basis, worst, n + m)
    if _maximize(table, basis, phase_one=True) is not None:
        raise ArithmeticError("補助問題の上限を検証できません。")
    objective = table.pop()
    if objective[-1] < 0:
        return None, tuple(objective[n : n + m])

    # If t is still basic it has value zero. A pivot of either sign
    # preserves all right sides. The original slack columns have full
    # row rank, so some ordinary column has a nonzero entry in this row.
    if n + m in basis:
        i = basis.index(n + m)
        j = next(j for j, value in enumerate(table[i][:-2]) if value)
        _pivot(table, basis, i, j)
    for row in table:
        del row[-2]
    return table, basis


def _point(table, basis, n):
    point = [Q(0)] * n
    for i, j in enumerate(basis):
        if j < n:
            point[j] = table[i][-1]
    return tuple(point)


def permits(point, A, b, strict):
    return all(
        x > 0 if s else x >= 0 for x, s in zip(point, strict, strict=True)
    ) and all(dot(a, point) <= rhs for a, rhs in zip(A, b, strict=True))


def excludes(weights, A, b, strict):
    coeff = [dot(weights, a) for a in zip(*A, strict=True)]
    upper = dot(weights, b)
    return (
        min(weights) >= 0
        and min(coeff) >= 0
        and upper <= 0
        and upper < dot(coeff, strict)
    )


def feasible(A, b, strict):
    """Resolve open faces exactly. There is no small positive tolerance.

    Write x=(v+d)/(1+t), v,t ≥ 0, d the indicator of the strict indices.
    All and only permitted signs have this form. Thus Av-bt ≤ b-Ad.
    A separating vector on this system gives λb ≤ 0 and λb < λAd.
    """
    d = tuple(map(Q, strict))
    rows = [(*a, -rhs) for a, rhs in zip(A, b, strict=True)]
    right = [rhs - dot(a, d) for a, rhs in zip(A, b, strict=True)]
    if min(right) >= 0:
        point = d
    else:
        table, basis = _phase_one(rows, right)
        if table is None:
            if not excludes(basis, A, b, d):
                raise ArithmeticError(
                    "測定値が両立しないことを示す係数を検証できません。"
                )
            return None, basis
        answer = _point(table, basis, len(d) + 1)
        scale = 1 + answer[-1]
        point = tuple((x + s) / scale for x, s in zip(answer[:-1], d, strict=True))
    if not permits(point, A, b, d):
        raise ArithmeticError("測定区間すべてを満たす熱量を検証できません。")
    return point, None


def _objective(table, basis, u):
    # value - u·x = 0. Eliminate basic columns using the current basis.
    # At optimum the coefficients on the slacks are dual prices.
    row = [-Q(x) for x in u] + [Q(0)] * (len(basis) + 1)
    for i, j in enumerate(basis):
        if row[j]:
            _subtract(row, row[j], table[i])
    return row


def _ray(table, basis, n, enter):
    # Move the nonbasic entering variable at unit speed, with all
    # other nonbasic variables fixed. The entering column may be a slack.
    direction = [Q(j == enter) for j in range(n)]
    for i, j in enumerate(basis):
        if j < n:
            direction[j] = -table[i][enter]
    return tuple(direction)


def _validate(A, b, objectives):
    if not A or not A[0] or len(A) != len(b) or not objectives:
        raise ValueError("制約行列、右辺、目的関数の個数を確認してください。")
    n = len(A[0])
    if any(len(row) != n for row in (*A, *objectives)):
        raise ValueError("制約行列と目的関数の列数が一致しません。")
    if any(type(x) not in (Q, int) for row in (b, *A, *objectives) for x in row):
        raise TypeError("係数は整数または Fraction で指定してください。")


def optimize(A, b, objectives):
    """Maximize each u·x on the closed polyhedron x ≥ 0, Ax ≤ b.

    Inputs are nonempty rows of integers or Fractions. Reuse the previous
    optimum's basis. Each (x, v) consists of two tuples of Fractions with
    v ≥ 0, vA ≥ u and v·b = u·x. Raise ValueError for an empty feasible
    set or UnboundedError if any objective is unbounded above.
    """
    _validate(A, b, objectives)
    n = len(A[0])
    closed = (False,) * n
    table, basis = _phase_one(A, b)
    if table is None:
        if not excludes(basis, A, b, closed):
            raise ArithmeticError("実行不能を示す係数を検証できません。")
        raise ValueError("すべての制約を満たす非負の解がありません。")

    columns = tuple(zip(*A, strict=True))
    results = []
    for number, u in enumerate(objectives, start=1):
        table.append(_objective(table, basis, u))
        enter = _maximize(table, basis)
        x = _point(table, basis, n)
        if not permits(x, A, b, closed):
            raise ArithmeticError("線形計画の解が元の制約を満たしません。")
        if enter is not None:
            ray = _ray(table, basis, n, enter)
            if not permits(ray, A, (0,) * len(A), closed) or dot(ray, u) <= 0:
                raise ArithmeticError(
                    "目的関数が上に非有界となる方向を検証できません。"
                )
            raise UnboundedError(f"{number} 番目の目的関数は上に非有界です。")
        v = tuple(table.pop()[n:-1])
        if (
            min(v) < 0
            or any(dot(v, col) < c for col, c in zip(columns, u, strict=True))
            or dot(v, b) != dot(u, x)
        ):
            raise ArithmeticError("線形計画の双対解と目的値を検証できません。")
        results.append((x, v))
    return results
