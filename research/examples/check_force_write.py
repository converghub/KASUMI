#!/usr/bin/env python3
"""Independent rational check of the frozen cube-x experiment.

From the repository root, after setting up the CAE Python environment:
  kasumi-cae/build/runtime/bin/python research/examples/check_force_write.py .

Only NumPy (for reading the NPZ archive) and the standard library are used.
No KASUMI implementation, saved pressure iterate or error witness is used to
obtain the ideal correction. This deliberately expensive verification solves
the discrete weighted minimization exactly, independently of the certificates.
The input includes the frozen binary64 conductances. No claim is made here
about their geometric approximation, the complete force or the continuum PDE.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod
from pathlib import Path

import numpy as np

CELLS = 116  # Exterior reservoir has index 116
EDGES = 200  # Free face rates
ALL_FACES = 270
VERTICES = range(4)
AXES = range(3)
PAIRS = tuple(combinations(VERTICES, 2))

# Units in CaseForceCubeRound.lean
LOAD_SCALE = 10080 * 2**192
WEIGHT_SCALE = 2**53
FLOW_SCALE = LOAD_SCALE * WEIGHT_SCALE
UPPER = Q(8852406848632217, 2**57)
LOWER = UPPER - Q(1, 2**57)
MIDPOINT = (LOWER + UPPER) / 2


def check(condition, why):
    if not condition:
        raise AssertionError(why)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def interpolate(vectors, weights):
    return [dot(column, weights) for column in zip(*vectors, strict=True)]


def det(rows):
    (a, b, c), (d, e, f), (g, h, i) = rows
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def shape(x):
    """Quadratic tetrahedral basis at barycentric coordinates x."""
    return [a * (2 * a - 1) for a in x] + [4 * x[i] * x[j] for i, j in PAIRS]


def derivative(x, direction):
    """Directional derivatives in barycentric increments of sum zero."""
    vertex = [(4 * a - 1) * b for a, b in zip(x, direction, strict=True)]
    edge = [4 * (x[i] * direction[j] + direction[i] * x[j]) for i, j in PAIRS]
    return vertex + edge


def gradient(field, x):
    """Rows give reference derivatives in the three coordinate directions."""
    return [
        interpolate(field, derivative(x, [int(i == j) - int(j == 0) for j in VERTICES]))
        for i in range(1, 4)
    ]


def quadrature():
    """Check a five-point volume rule on all monomials of degree at most 3."""
    nodes = [([Q(1, 4)] * 4, -Q(4, 5) / 6)]
    for i in VERTICES:
        nodes.append(([Q(1, 2) if i == j else Q(1, 6) for j in VERTICES], Q(9, 20) / 6))
    for k in range(4):
        for term in combinations_with_replacement(VERTICES, k):
            value = sum(w * prod(x[i] for i in term) for x, w in nodes)
            target = Q(prod(factorial(term.count(i)) for i in VERTICES), factorial(3 + k))
            check(value == target, ("volume rule", term))
    return nodes


def orientation(points, cell):
    # Rows of the map gradient are affine. If all 4^3 mixed determinants
    # have one strict sign then every convex combination has that sign.
    rows = [gradient(points, [int(i == j) for j in VERTICES]) for i in VERTICES]
    signs = set()
    for i, j, k in product(VERTICES, repeat=3):
        value = det([rows[i][0], rows[j][1], rows[k][2]])
        check(value != 0, ("singular mixed determinant", cell))
        signs.add(1 if value > 0 else -1)
    check(len(signs) == 1, ("mixed determinant signs", cell))
    return signs.pop()


def integrate(points, velocity, chi, sign, rule):
    """Net outflow and four outward linear RT0 reaction coefficients."""
    outflow = 0
    reactions = [[0] * 3 for _ in VERTICES]
    for x, weight in rule:
        # The derivative in t of det(grad X + t grad u) at t=0,
        # times the orientation, equals |det grad X| div_X u.
        # Each determinant is cubic, including on the curved mesh.
        dx = gradient(points, x)
        du = gradient(velocity, x)
        outflow += sign * weight * sum(det(dx[:j] + [du[j]] + dx[j + 1 :]) for j in AXES)
        test = dot(shape(x), chi)
        value = interpolate(velocity, shape(x))
        for face in VERTICES:
            # The unit outward RT0 vector is 2(x - vertex_face).
            # The factor 2 cancels the skew form's 1/2. Its quartic
            # terms cancel between the two directional derivatives.
            tangent = [v - int(j == face) for j, v in enumerate(x)]
            basis = derivative(x, tangent)
            test_d = dot(basis, chi)
            value_d = interpolate(velocity, basis)
            for axis in AXES:
                reactions[face][axis] -= weight * (test * value_d[axis] - value[axis] * test_d)
    return outflow, reactions


@dataclass
class Graph:
    free: list[int]
    ends: list[tuple[int, int]]
    weight: list[Q]
    demand: list[Q]
    loads: list[list[Q]]

    def net(self, rates):
        result = [0] * (CELLS + 1)
        for (i, j), rate in zip(self.ends, rates, strict=True):
            result[i] += rate
            result[j] -= rate
        return result

    def residual(self, rates):
        return [v - b for v, b in zip(self.net(rates), self.demand, strict=True)][:CELLS]

    def loss(self, rates, ideal):
        return sum((a - b) ** 2 / w for a, b, w in zip(rates, ideal, self.weight, strict=True))


def load_mesh(path):
    shapes = {
        "points": (236, 3),
        "velocity": (236, 3),
        "body": (70,),
        "nodes": (CELLS, 10),
        "face": (CELLS, 4),
        "sign": (CELLS, 4),
        **{name: (ALL_FACES,) for name in ("raw", "stored", "lift", "weight", "free")},
    }
    data = {}
    with np.load(path, allow_pickle=False) as archive:
        for key, size in shapes.items():
            a = archive[key]
            check(a.shape == size, ("shape", key))
            if key in ("nodes", "body", "sign", "face"):
                check(a.dtype.kind == "i", ("index", key))
            elif key == "free":
                check(a.dtype.kind == "b", key)
            else:
                check(a.dtype == np.float64 and np.isfinite(a).all(), ("binary64", key))
            data[key] = a.tolist()
    return data


def assemble(data):
    points = [list(map(Q, row)) for row in data["points"]]
    velocity = [list(map(Q, row)) for row in data["velocity"]]
    body = set(data["body"])
    free = [e for e, on in enumerate(data["free"]) if on]
    check(len(free) == EDGES and len(body) == 70, "entity counts")
    check(all(0 <= i < len(points) and not any(velocity[i]) for i in body), "moving body")
    rule = quadrature()
    midpoint = {}
    facets = {}
    loads = [[0] * ALL_FACES for _ in AXES]
    demand = []
    for i, ids in enumerate(data["nodes"]):
        check(len(set(ids)) == 10 and min(ids) >= 0 and max(ids) < len(points), ("cell", i))
        for k, (j, t) in enumerate(PAIRS):
            edge = tuple(sorted((ids[j], ids[t])))
            check(midpoint.setdefault(edge, ids[k + 4]) == ids[k + 4], ("midpoint", edge))
        coords = [points[p] for p in ids]
        sign = orientation(coords, i)
        outflow, local = integrate(
            coords, [velocity[p] for p in ids], [int(p in body) for p in ids], sign, rule
        )
        demand.append(-outflow)
        for j, reaction in enumerate(local):
            e = data["face"][i][j]
            s = data["sign"][i][j]
            check(0 <= e < ALL_FACES and s in (-1, 1), ("incidence", i, j))
            vertices = [ids[k] for k in VERTICES if k != j]
            inversions = sum(a > b for a, b in combinations(vertices, 2))
            sense = sign * (-1) ** (j + inversions)
            facets.setdefault(tuple(sorted(vertices)), []).append((i, e, s, sense))
            for axis in AXES:
                loads[axis][e] += s * reaction[axis]
    check(len(set(midpoint.values())) == len(midpoint), "repeated midpoint")
    ends = {}
    wall = set()
    for face, adjacent in facets.items():
        i, e, s, sense = adjacent[0]
        check(e not in ends and s == 1, ("owner", e))
        nodes = [*face, *[midpoint[p] for p in combinations(face, 2)]]
        if len(adjacent) == 2:
            j, other, t, other_sense = adjacent[1]
            check((other, t, other_sense) == (e, -1, -sense), ("pair", e))
            check(data["free"][e], ("fixed internal face", e))
        else:
            check(len(adjacent) == 1, ("nonmanifold face", e))
            j = CELLS
            external = any(all(points[k][a] == end for k in nodes) for a in AXES for end in (0, 1))
            if not external:
                wall.update(nodes)
            outlet = all(points[k][0] == 1 for k in nodes)
            check(data["free"][e] == outlet, ("boundary type", e))
        ends[e] = (i, j)
    check(len(ends) == ALL_FACES and wall == body, "mesh boundary")
    demand.append(-sum(demand))
    return Graph(
        free,
        [ends[e] for e in free],
        [Q(data["weight"][e]) for e in free],
        demand,
        [[row[e] for e in free] for row in loads],
    )


def compare_tables(data, graph, source):
    """Read the generated Lean literals, including zero-based archive IDs."""

    def endpoints(label):
        values = re.findall(label + r" := fun e => \(\[([^\]]*)\] : List Cell\)", source)
        check(len(values) == 1, ("expected one endpoint table", label))
        return list(map(int, values[0].split(",")))

    def vectors(label):
        blocks = re.findall(
            "^  " + label + r" := fun i => \(\[([^\]]*)\] : List ℤ\)", source, re.MULTILINE
        )
        return [list(map(int, block.split(","))) for block in blocks]

    check(
        list(zip(endpoints("dst"), endpoints("src"), strict=True)) == graph.ends, "graph incidence"
    )
    check(vectors("b") == [[FLOW_SCALE * x for x in graph.demand]], "integrated demand")
    check(vectors("w") == [[WEIGHT_SCALE * x for x in graph.weight]], "conductances")
    check(
        vectors("l") == [[LOAD_SCALE * x for x in row] for row in graph.loads[:2]],
        "linear x/y reaction tables",
    )
    ids = []
    for line in source.splitlines():
        if "-- archive face" not in line:
            continue
        e = int(line.split()[-1])
        ids.append(e)
        values = [Q(int(m), 2 ** int(n)) for m, n in re.findall(r"⟨(-?\d+), (\d+)⟩", line)]
        check(
            values == [Q(data[key][e]) for key in ("raw", "stored", "lift")],
            ("binary64 operands", e),
        )
        raw, stored, lift = values
        check(lift == binary64(stored - raw)[0], ("archived subtraction", e))
        if not data["free"][e]:
            check(stored == raw, ("prescribed face", e))
    fixed = [i for i, free in enumerate(data["free"]) if not free]
    check(ids == graph.free + fixed, "archive IDs and row order")
    print("Checked 400 endpoints, 117 demands, 200 weights, 400 load coefficients, 810 words.")


def exact_solution(graph):
    """Solve B W B^T p = b with zero pressure at the exterior vertex.

    Rational symmetric elimination orders pivots by current row length.
    All pivots are positive. Feasibility and stationarity then identify
    the unique minimizer of the inverse-conductance weighted square.
    """
    rows = [{i: Q(0)} for i in range(CELLS)]
    rhs = graph.demand[:CELLS]
    for (i, j), w in zip(graph.ends, graph.weight, strict=True):
        check(w > 0, ("conductance", i, j))
        rows[i][i] += w
        if j != CELLS:
            rows[j][j] += w
            rows[j][i] = rows[j].get(i, 0) - w
            rows[i][j] = rows[i].get(j, 0) - w
    order = []
    active = set(range(CELLS))
    while active:
        i = min(active, key=lambda j: (len(rows[j]), j))
        active.remove(i)
        order.append(i)
        check(rows[i][i] > 0, ("pivot", i))
        for j in rows[i]:
            if j == i:
                continue
            check(j in active, ("pivot order", i, j))
            multiplier = rows[j].pop(i) / rows[i][i]
            rhs[j] -= multiplier * rhs[i]
            for k, term in rows[i].items():
                if k != i:
                    rows[j][k] = rows[j].get(k, 0) - multiplier * term
    pressure = [Q(0)] * (CELLS + 1)
    for i in reversed(order):
        other = sum(v * pressure[j] for j, v in rows[i].items() if j != i)
        pressure[i] = (rhs[i] - other) / rows[i][i]
    rates = [
        w * (pressure[i] - pressure[j]) for (i, j), w in zip(graph.ends, graph.weight, strict=True)
    ]
    check(graph.net(rates) == graph.demand, "primal feasibility")
    for (i, j), w, u in zip(graph.ends, graph.weight, rates, strict=True):
        check(u / w == pressure[i] - pressure[j], ("stationarity", i, j))
    print(
        f"Exact solution confirmed. Largest denominator has "
        f"{max(x.denominator.bit_length() for x in rates)} bits."
    )
    return rates


def binary64(value):
    """Even nearest, other bracketing neighbor, and midpoint flag.

    Zero is exact. The nonzero inputs in this case lie well within the
    normal range, so the local grid spacing is 2^(floor(log2 |x|) - 52).
    """
    if not value:
        return Q(0), Q(0), False
    magnitude = abs(value)
    power = magnitude.numerator.bit_length() - magnitude.denominator.bit_length()
    if magnitude < Q(2) ** power:
        power -= 1
    check(-1022 < power < 1023, "value outside the supported normal range")
    step = Q(2) ** (power - 52)
    base, remainder = divmod(magnitude, step)
    check(2**52 <= base < 2**53, "significand range")
    tie = 2 * remainder == step
    up = int(2 * remainder > step or (tie and base % 2 == 1))
    signed = step if value > 0 else -step
    same = (base + up) * signed
    other = (base + 1 - up) * signed if remainder else same
    check(Q(float(value)) == same, "conversion cross-check")
    return same, other, tie


def round_once(value):
    nearest, _, tie = binary64(value)
    check(not tie, "unexpected final midpoint")
    return nearest


class Choices:
    """A bit selects the neighbor opposite the even-nearest value."""

    def __init__(self, data, graph):
        self.base = []
        self.other = []
        self.ties = []
        self.inexact = []
        for e, number in enumerate(graph.free):
            exact = Q(data["stored"][number]) - Q(data["raw"][number])
            nearest, other, tie = binary64(exact)
            self.base.append(nearest)
            self.other.append(other)
            if tie:
                self.ties.append(e)
            if exact != nearest:
                self.inexact.append(e)
        check(self.inexact == [2, 41, 55, 61, 69, 85, 114, 125, 161, 164, 173], "inexact rows")
        check(self.ties == [41, 69, 85, 114, 125, 161, 164], "midpoint rows")
        away = sum(
            1 << i for i, e in enumerate(self.ties) if abs(self.other[e]) > abs(self.base[e])
        )
        check(away == 6, "uniform away mask")
        print("Midpoint indices (free, archive)", [(e, graph.free[e]) for e in self.ties])

    def field(self, mask, faithful=False):
        values = self.base.copy()
        for i, e in enumerate(self.inexact if faithful else self.ties):
            if mask >> i & 1:
                values[e] = self.other[e]
        return values


def check_recovery(report, graph, choices, ideal):
    """The archived physical scale is exactly one on the unit cube."""
    for axis, row in zip("xyz", graph.loads, strict=True):
        rec = report["recovered"][axis]
        target = dot(row, ideal)
        written = dot(row, choices.base)
        low, high = map(Q, rec["interval"])
        check(low <= target <= high, ("recovered enclosure", axis))
        check(Q(rec["written"]) == written, ("written contribution", axis))
        check(float(round_once(written)).hex() == rec["written_hex"], ("written word", axis))
        word = round_once(target)
        check(round_once(low) == word == round_once(high), ("rounding interval", axis))
        check(float(word).hex() == rec["ideal_hex"] and word == rec["value"], ("ideal word", axis))
    print("All three archived recovery intervals and words match the exact solution.")


def loss_bounds(source, mask):
    """Read endpoints from bit_loss and pair_loss in CaseForceBitBound."""
    term = rf"10\^53 \* \(2\^53 \* loss \(field {mask}\)\)"
    lower = re.findall(r"(\d+) ≤ " + term, source)
    upper = re.findall(term + r" ≤ (\d+)", source)
    check(len(lower) == len(upper) == 1, ("expected one loss interval", mask))
    return int(lower[0]), int(upper[0])


def check_switch(graph, prior, after, edge, archive, i, j):
    check(graph.free[edge] == archive and graph.ends[edge] == (i, j), ("switch", edge))
    step = Q(1, 2**59)
    check([k for k in range(EDGES) if prior[k] != after[k]] == [edge], "single-face change")
    check(after[edge] - prior[edge] == step, ("face increment", edge))
    x, y = graph.residual(prior), graph.residual(after)
    check([k for k in range(CELLS) if x[k] != y[k]] == [i, j], ("pair", i, j))
    check(y[i] - x[i] == x[j] - y[j] == step, ("net outflow change", i, j))
    check(x[i] < y[i] < y[j] < x[j] and x[i] * x[j] > 0, "same-sign contraction")
    # A strict convex combination of x and the permutation swapping i,j.
    # Only net cell outflows are compared. No division by cell volumes.
    theta = step / (x[j] - x[i])
    check(0 < theta < Q(1, 2), "strict mix")
    check(y[i] == (1 - theta) * x[i] + theta * x[j], "first mixture")
    check(y[j] == (1 - theta) * x[j] + theta * x[i], "second mixture")
    check(sum(map(abs, x)) == sum(map(abs, y)), "L1")
    check(max(map(abs, x)) == max(map(abs, y)), "maximum")
    print(f"Face {edge}, cells {i} and {j}, mixing fraction {float(theta):.12g}")


def check_cell_averages(data, graph, choices):
    """The same transfer can increase an unweighted norm of mean divergences."""
    rule = quadrature()

    def volume(k):
        x = [list(map(Q, data["points"][i])) for i in data["nodes"][k]]
        return abs(sum(w * det(gradient(x, pt)) for pt, w in rule))

    for start, end, i, j in ((3, 2, 57, 105), (20, 28, 69, 111)):
        x, y = (graph.residual(choices.field(code)) for code in (start, end))
        change = sum((abs(y[k]) - abs(x[k])) / volume(k) for k in (i, j))
        check(change > 0, ("mean divergence countercheck", start))
        print(f"{start} to {end}, unweighted sum of absolute cell means +{float(change):.12g}")


def compare(graph, choices, ideal, bounds):
    target = dot(graph.loads[0], ideal)
    transverse = dot(graph.loads[1], ideal)
    check(round_once(target) == UPPER, "ideal word")
    print(
        f"Ideal x {float(UPPER).hex()}, midpoint offset "
        f"{float((target - MIDPOINT) * 2**57):+.12g} ulp"
    )
    print(
        "mask  rounded x               x error              offset (ulp)      floor(loss * 10^53)"
    )
    losses, errors = {}, {}
    for mask in (0, 6, 3, 2, 20, 28):
        rates = choices.field(mask)
        x = dot(graph.loads[0], rates)
        y = dot(graph.loads[1], rates)
        losses[mask] = graph.loss(rates, ideal)
        errors[mask] = (x - target, y - transverse)
        word = round_once(x)
        check(word == (LOWER if mask in (0, 2) else UPPER), ("wrong x word", mask))
        scaled = losses[mask] * 10**53
        if mask in (3, 2, 20, 28):
            left, right = loss_bounds(bounds, mask)
            check(left <= scaled <= right, ("Lean loss bounds", mask))
        print(
            f"{mask:4}  {float(word).hex()}  {float(x - target):+.13e}  "
            f"{float((x - MIDPOINT) * 2**57):+.11f}    {scaled // 1}"
        )
    for a, b, e, archive, i, j in [(3, 2, 41, 65, 57, 105), (20, 28, 114, 156, 69, 111)]:
        check_switch(graph, choices.field(a), choices.field(b), e, archive, i, j)
        check(losses[b] < losses[a], ("weighted square", a, b))
        check(errors[b][0] - errors[a][0] == graph.loads[0][e] / 2**59, "linear effect")
        check(abs(errors[a][0]) < abs(errors[b][0]), ("larger absolute x error", a, b))
        print(f"{a} to {b}, signed x error ratio {float(errors[b][0] / errors[a][0]):+.12g}")
    check(errors[2][0] < errors[3][0] < 0, "bit case signs")
    x, y = errors[20]
    u, v = errors[28]
    check(x < 0 < u and u > -10 * x, "sign reversal and amplification")
    check(y < 0 and v < 0 and x * v != y * u, "transverse signs and independence")


def census(graph, choices, ideal):
    row = graph.loads[0]
    target = dot(row, ideal)
    errors = [dot(row, choices.field(i)) - target for i in range(128)]
    check(sum(x > 0 for x in errors) == 44 and sum(x < 0 for x in errors) == 84, "sign counts")
    best = min(map(abs, errors))
    check([i for i, x in enumerate(errors) if abs(x) == best] == [6], "nearest optimum")
    check(errors[0] < 0 < errors[6] and 908 < -errors[0] / errors[6] < 909, "uniform reversal")
    print(
        "128 nearest fields, 44 positive and 84 negative x errors, unique minimum magnitude at 6."
    )
    top = None
    good = better = 0
    for mask in range(2048):
        rates = choices.field(mask, faithful=True)
        residual = graph.residual(rates)
        ranked = sorted(range(CELLS), key=lambda k: abs(residual[k]), reverse=True)[:4]
        check(ranked[:3] == [77, 24, 75], ("leading cells", mask))
        current = tuple(residual[k] for k in ranked[:3])
        check(current[0] > current[1] > current[2] > abs(residual[ranked[3]]), "strict order")
        if top is None:
            top = current
        check(current == top, ("leading residuals", mask))
        x = dot(row, rates)
        good += round_once(x) == UPPER
        better += abs(x - target) < best
    print("2,048 faithful fields share leading cells 77, 24 and 75.", tuple(map(float, top)))
    # Additional rational enumerations, separate from the theorem counts.
    nearest_good = sum(round_once(target + x) == UPPER for x in errors)
    check((nearest_good, good, better) == (70, 1505, 4), "supplementary census")
    print(f"Ideal final x word for {nearest_good}/128 nearest and {good}/2048 faithful fields.")
    print(f"{better} faithful fields improve on the best nearest absolute x error.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, nargs="?", help="KASUMI repository root")
    supplied = parser.parse_args().root
    if supplied is None:
        supplied = next(
            (
                p
                for p in Path(__file__).resolve().parents
                if (p / "research/records/force-write").is_dir()
            ),
            Path.cwd(),
        )
    research = supplied / "research"
    case = research / "records/force-write/cube-x"
    formal = research / "proofs/formal"
    source = formal / "CaseForceCubeSource.lean"
    bounds = formal / "CaseForceBitBound.lean"
    archive = case / "projection.npz"
    report = case / "report.json"
    paths = (archive, source, bounds, report)
    hashes = {path: hashlib.sha256(path.read_bytes()).digest() for path in paths}
    data = load_mesh(archive)
    graph = assemble(data)
    compare_tables(data, graph, source.read_text(encoding="utf-8"))
    ideal = exact_solution(graph)
    choices = Choices(data, graph)
    check_recovery(json.loads(report.read_text(encoding="utf-8")), graph, choices, ideal)
    compare(graph, choices, ideal, bounds.read_text(encoding="utf-8"))
    check_cell_averages(data, graph, choices)
    census(graph, choices, ideal)
    for path, fingerprint in hashes.items():
        check(
            hashlib.sha256(path.read_bytes()).digest() == fingerprint, ("input changed", path.name)
        )
    print("PASS  cube-x independent check")


if __name__ == "__main__":
    main()
