"""Exact independent quadrature and elimination for the P2 archive tests.

This module imports neither the solver nor its math helpers. Every binary64
operand in the supplied arrays is interpreted as an exact rational number.
"""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import gcd, lcm


def _basis(point):
    bary = (1 - sum(point), *point)
    return [x * (2 * x - 1) for x in bary] + [
        4 * x * y for x, y in combinations(bary, 2)
    ]


def _derivative(point, direction):
    # The centered difference of a quadratic with any fixed step is exact.
    left = _basis([x - y for x, y in zip(point, direction, strict=True)])
    right = _basis([x + y for x, y in zip(point, direction, strict=True)])
    return [(b - a) / 2 for a, b in zip(left, right, strict=True)]


def _surface_rule(d):
    if d == 2:
        # Simpson integrates a cubic.
        for i, w in enumerate((1, 4, 1)):
            x = Q(i, 2)
            yield [1 - x, x], Q(w, 6)
    else:
        # A quartic restricted to the triangle, times the Duffy Jacobian,
        # has degrees <= (5,4). Boole's rule is exact through degree 5.
        rule = [(Q(i, 4), Q(w, 90)) for i, w in enumerate((7, 32, 12, 32, 7))]
        for (x, a), (y, b) in product(rule, repeat=2):
            if x != 1:
                yield [(1 - x) * (1 - y), x, (1 - x) * y], a * b * (1 - x)


@cache
def _samples(d, opposite):
    out = []
    for face_point, weight in _surface_rule(d):
        face_point.insert(opposite, Q(0))
        pt = face_point[1:]
        rows = [_basis(pt)]
        for k in range(d):
            rows.append(_derivative(pt, [int(i == k) for i in range(d)]))
        # Clear reference denominators before evaluating the determinants.
        den = lcm(*(n.denominator for row in rows for n in row))
        factors = [[int(den * value) for value in row] for row in rows]
        out.append((weight / den**d, factors))
    return out


def _det(columns):
    if len(columns) == 2:
        (a, b), (c, d) = columns
        return a * d - b * c
    (a, b, c), (d, e, f), (g, h, i) = columns
    return a * (e * i - f * h) + b * (f * g - d * i) + c * (d * h - e * g)


def _dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def _clear(array):
    pairs = [[float(x).as_integer_ratio() for x in row] for row in array]
    den = max(b for row in pairs for _, b in row)  # all denominators are powers of 2
    return [[a * (den // b) for a, b in row] for row in pairs], den


def face_integrals(data):
    """Recover outward flux using full cell derivatives and Cramer's rule."""
    d = data["velocity"].shape[1]
    coords, sx = _clear(data["points"])
    velocity, su = _clear(data["velocity"])
    common = su * sx ** (d - 1)
    flux = [None] * len(data["raw"])
    for nodes, faces, signs in zip(
        data["nodes"].tolist(),
        data["face"].tolist(),
        data["sign"].tolist(),
        strict=True,
    ):
        geometry = list(zip(*(coords[i] for i in nodes)))
        field = list(zip(*(velocity[i] for i in nodes)))
        orientation = None
        for side, (f, sense) in enumerate(zip(faces, signs, strict=True)):
            value = Q(0)
            for weight, rows in _samples(d, side):
                jac = [[_dot(row, col) for col in geometry] for row in rows[1:]]
                det = _det(jac)
                if det == 0 or (orientation is not None and orientation * det < 0):
                    raise ArithmeticError("Degenerate or folded test element")
                orientation = 1 if det > 0 else -1
                u = [_dot(rows[0], col) for col in field]
                # |det J| J^{-1} u dotted with the outward reference
                # normal density, either -e_{side-1} or (1,...,1).
                if side:
                    jac[side - 1] = u
                    area = -_det(jac)
                else:
                    area = sum(_det(jac[:k] + [u] + jac[k + 1 :]) for k in range(d))
                value += weight * orientation * area
            q = sense * value / common
            if flux[f] is not None and flux[f] != q:
                raise ArithmeticError("Opposite face traces disagree")
            flux[f] = q
    if None in flux:
        raise ArithmeticError("Missing face")
    return flux


def _hammer(d):
    # Integral divided by the volume of the unit simplex.
    n = d + 1
    yield [Q(1, n)] * d, Q(-(n**2), 4 * (n + 1))
    for i in range(n):
        yield (
            [Q(3 if i == j else 1, n + 2) for j in range(1, n)],
            Q((n + 2) ** 2, 4 * n * (n + 1)),
        )


def reaction_rows(data):
    """Differentiate both P2 factors independently at each cubature node."""
    if not len(data["body"]):
        return []
    velocity = [list(map(Q, row)) for row in data["velocity"].tolist()]
    d = len(velocity[0])
    rows = [[Q(0)] * len(data["free"]) for _ in range(d)]
    body = set(data["body"].tolist())
    for nodes, faces, signs in zip(
        data["nodes"].tolist(),
        data["face"].tolist(),
        data["sign"].tolist(),
        strict=True,
    ):
        if body.isdisjoint(nodes):
            continue
        mark = [int(i in body) for i in nodes]
        field = list(zip(*(velocity[i] for i in nodes)))
        # The quartic terms cancel in the skew product. The remaining
        # cubic is integrated exactly by the Hammer rule.
        for point, weight in _hammer(d):
            basis = _basis(point)
            chi = _dot(mark, basis)
            u = [_dot(col, basis) for col in field]
            for side, (f, sign) in enumerate(zip(faces, signs, strict=True)):
                if not data["free"][f]:
                    continue
                ray = [x - int(side == i) for i, x in enumerate(point, 1)]
                db = _derivative(point, ray)
                dc = _dot(mark, db)
                for row, value, col in zip(rows, u, field, strict=True):
                    row[f] += (
                        weight * sign * (value * dc - chi * _dot(col, db)) / (2 * d)
                    )
    return rows


def net(data, flux):
    return [
        sum(s * flux[f] for f, s in zip(faces, signs, strict=True))
        for faces, signs in zip(
            data["face"].tolist(), data["sign"].tolist(), strict=True
        )
    ]


def _integers(values):
    den = lcm(*{z.denominator for z in values})
    return [z.numerator * (den // z.denominator) for z in values], den


def project(data, *origins):
    """Solve the reduced Laplacian exactly with multiple predictor columns.

    We neither read a supplied pressure nor use the tree or dual certificates.
    """
    n = len(data["nodes"])
    incidence = [[] for _ in data["free"]]
    for i, (faces, signs) in enumerate(
        zip(data["face"].tolist(), data["sign"].tolist(), strict=True)
    ):
        for f, s in zip(faces, signs, strict=True):
            incidence[f].append((i, s))
    w = list(map(Q, data["weight"].tolist()))
    rows = [{} for _ in range(n)]
    for f, pair in enumerate(incidence):
        if data["free"][f]:
            for i, a in pair:
                for j, b in pair:
                    rows[i][j] = rows[i].get(j, 0) + a * b * w[f]
    for k, origin in enumerate(origins, n):
        for row, value in zip(rows, net(data, origin), strict=True):
            row[k] = value
    # Clear row denominators and perform fraction-free elimination.
    # Maintain the symmetric sparsity pattern, including any canceled entries.
    for row in rows:
        values, _ = _integers(row.values())
        row.update(zip(row, values, strict=True))
    remaining = set(range(n))
    order = []
    while remaining:
        i = min(remaining, key=lambda k: (len(rows[k]), k))
        remaining.remove(i)
        order.append(i)
        pivot = rows[i][i]
        if pivot <= 0:
            raise ArithmeticError("Reduced Laplacian is not positive definite")
        for j in rows[i].keys() & remaining:
            target = rows[j]
            a = target.pop(i)
            scale = gcd(pivot, a)
            p, b = pivot // scale, a // scale
            for k in (target.keys() | rows[i].keys()) - {i}:
                target[k] = p * target.get(k, 0) - b * rows[i].get(k, 0)
            # Remove common factors to keep the exact elimination small.
            scale = gcd(*target.values())
            for k in target:
                target[k] //= scale
    targets = []
    for k, origin in enumerate(origins, n):
        column = [Q(0)] * n
        for i in reversed(order):
            rhs = Q(rows[i][k]) - sum(
                a * column[j] for j, a in rows[i].items() if j < n and j != i
            )
            column[i] = rhs / rows[i][i]
        target = list(origin)
        for f, pair in enumerate(incidence):
            if data["free"][f]:
                target[f] -= w[f] * sum(a * column[i] for i, a in pair)
        if any(net(data, target)):
            raise ArithmeticError("Unbalanced exact projection")
        targets.append(target)
    return targets


def readings(data, installed, target, rows):
    """Evaluate all observables by direct comparison against the exact field."""
    # Use a common denominator in each group to avoid a rational reduction
    # per term of the kinetic energy and the norm squared.
    costs, scale = _integers([1 / Q(t) for t in data["weight"].tolist()])
    values, den = _integers([*installed, *target])
    x, y = values[: len(target)], values[len(target) :]
    diff = [a - b for a, b in zip(x, y, strict=True)]
    if any(e for e, free in zip(diff, data["free"], strict=True) if not free):
        raise ArithmeticError("Prescribed face changed")
    out = {
        "twice_kinetic": Q(
            sum((a * a - b * b) * t for a, b, t in zip(x, y, costs, strict=True)),
            scale * den**2,
        ),
        "error_squared": Q(
            sum(a * a * t for a, t in zip(diff, costs, strict=True)), scale * den**2
        ),
    }
    for axis, row in zip("xyz", rows):
        weights, factor = _integers(row)
        out["force_" + axis] = Q(_dot(weights, diff), factor * den)
    return out
