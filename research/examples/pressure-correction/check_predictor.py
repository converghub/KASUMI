#!/usr/bin/env python3
"""Check a joint predictor and pressure bound by rational arithmetic.

This is a dense example for Proposition 1 and FaceFusion.certificate.
All fields are taken from the same frozen input. A pressure-only Lean
instance may be emitted using the computed predictor and reconstructed flux.
"""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
import re
from random import Random

DEMO = Path(__file__).with_name("predictor.json")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique(items):
    out = {}
    for k, value in items:
        require(k not in out, "duplicate field " + k)
        out[k] = value
    return out


def rational(x):
    require(type(x) is int or (type(x) is str and re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*)?", x)),
            "use integer values or strings such as -2/3")
    return Q(x)


def vector(x, size=None):
    require(type(x) is list and (size is None or len(x) == size), "vector length")
    return [rational(v) for v in x]


def matrix(x, m, n):
    require(type(x) is list and len(x) == m, "matrix height")
    return [vector(row, n) for row in x]


def dot(x, y):
    require(len(x) == len(y), "dot product")
    return sum((a*b for a, b in zip(x, y)), Q(0))


def evaluate(data):
    required = {"M", "source", "w", "eta", "I", "edges", "storage", "p", "h", "a"}
    require(type(data) is dict and set(data) == required, "missing or extra JSON fields")
    w, p = vector(data["w"]), vector(data["p"])
    k, n = len(w), len(p)
    s, a = vector(data["storage"], n), vector(data["a"], n)
    require(all(x >= 0 for x in s), "negative storage")
    M = matrix(data["M"], k, k)
    source, eta = vector(data["source"], k), vector(data["eta"], k)
    require(all(x >= 0 for x in eta), "negative envelope")
    for i, row in enumerate(M):
        off = [abs(x) if i != j else Q(0) for j, x in enumerate(row)]
        require(row[i] > sum(off), f"strict row dominance at row {i}")
        require(abs(dot(row, w)-source[i]) + dot(off, eta) <= row[i]*eta[i],
                f"predictor envelope at row {i}")
    h = vector(data["h"])
    m = len(h)
    I = matrix(data["I"], m, k)
    edges = data["edges"]
    require(type(edges) is list and len(edges) == m, "edge count")
    residual = [-s[i]*(p[i]+a[i]) for i in range(n)]
    velocity = Q(0)
    pressure = sum((x*y*y for x, y in zip(s, a)), Q(0))
    faces = []
    for j, edge in enumerate(edges):
        require(type(edge) is list and len(edge) == 3, "edge shape")
        i, l, weight = edge
        require(all(type(v) is int and 0 <= v < n for v in (i, l)), "edge endpoint")
        weight = rational(weight)
        require(weight > 0, "nonpositive conductance")
        predicted = dot(I[j], w)
        saved = predicted-weight*(p[l]-p[i])
        residual[i] -= saved-h[j]
        residual[l] += saved-h[j]
        velocity += dot(list(map(abs, I[j])), eta)**2 / weight
        pressure += h[j]**2 / weight
        faces.append((i, l, weight, predicted, saved))
    require(not any(residual), "pressure lift must reproduce every cell residual")
    bounds = dict(predictor_squared_upper=str(velocity), pressure_squared_upper=str(pressure),
                  joint_squared_upper=str(velocity+pressure))
    cells = [(x, x, y) for x, y in zip(s, p)]
    return bounds, cells, faces


def emit(data, threshold):
    _, cells, faces = evaluate(data)
    tokens = ["predictor", len(cells), len(faces), rational(threshold)]
    return " ".join(map(str, tokens + [v for row in cells+faces for v in row]))


def generated_controls():
    """Test the identity against independent gauge-fixed solves with known z."""
    from exact.cascade_pressure_exact_verify import Problem, connected, eliminate, system

    def pressure(flux):
        data = Problem("control", 0, cells, [(i, j, c, v, 0) for (i, j, c), v in zip(edges, flux)])
        A, b = system(data, Q(0))
        pinned = {g[0] for g in connected(data) if not any(s[i] for i in g)}
        keep = [i for i in range(n) if i not in pinned]
        y = eliminate([[A[i][j] for j in keep] for i in keep], [b[i] for i in keep])
        result = [Q(0)]*n
        for i, v in zip(keep, y):
            result[i] = v
        require([dot(row, result) for row in A] == b, "independent solve")
        return result

    def flow(x, y):
        return [dot(row, x) - c*(y[j]-y[i]) for row, (i, j, c) in zip(I, edges)]

    def energy(x, y):
        return sum(c*((x[j]-x[i])-(y[j]-y[i]))**2 for i, j, c in edges) + sum(
            c*(a-b)**2 for c, a, b in zip(s, x, y))

    def kinetic(x, y):
        return sum((Q(a-b)**2 / c for a, b, (_, _, c) in zip(x, y, edges)), Q(0))

    rng = Random(12272026)

    def sample(length):
        return [rng.randint(-3, 3) for _ in range(length)]

    for trial in range(36):
        k, n = rng.randint(1, 6), rng.randint(1, 7)
        edges = [[rng.randrange(n), rng.randrange(n), rng.randint(1, 4)] for _ in range(trial % 12)]
        I = [sample(k) for _ in edges]
        s = [rng.randrange(trial % 3+1) for _ in range(n)]
        M, margins = [sample(k) for _ in range(k)], [rng.randint(1, 4) for _ in range(k)]
        for i, row in enumerate(M):
            row[i] = sum(map(abs, row))-abs(row[i])+margins[i]
        w, z, p = sample(k), sample(k), sample(n)
        source = [dot(row, z) for row in M]
        e = max(abs(dot(row, w)-r)/m for row, r, m in zip(M, source, margins))
        data = dict(M=M, I=I, w=w, source=list(map(str, source)), eta=[str(e)]*k,
                    edges=edges, storage=s, p=p, h=list(map(str, flow(w, p))), a=[-v for v in p])
        bounds, cells, faces = evaluate(data)
        u = [r[3] for r in faces]
        v = [dot(row, z) for row in I]
        q, a = pressure(u), pressure(v)
        error = kinetic([r[4] for r in faces], flow(z, a)) + sum(
            c*(x-y)**2 for c, x, y in zip(s, a, p))
        require(error + energy(q, a) == kinetic(u, v) + energy(q, p), "predictor identity")
        require(error <= Q(bounds["joint_squared_upper"]), "joint bound")


def controls():
    sample = json.loads(DEMO.read_text(), object_pairs_hook=unique)
    bounds, _, faces = evaluate(sample)
    require(bounds == dict(predictor_squared_upper="1", pressure_squared_upper="1/4",
                            joint_squared_upper="5/4"), "demo bound")
    require(faces == [(0, 1, 1, Q(1, 2), Q(1, 2))], "demo reconstruction")
    require(evaluate(dict(sample, p=[8, 8]))[0] == bounds, "free gauge")
    exact = dict(sample, w=[1, 1], eta=[0, 0], p=["-1/2", "1/2"], h=[0])
    require(evaluate(exact)[0]["joint_squared_upper"] == "0", "exact solve")
    extra = dict(sample, edges=[[0, 1, 1], [1, 0, 1], [0, 0, 2]],
                 I=[[1, 0], [0, 1], [1, -1]], storage=[1, 1], h=[0, 0, 0], a=[-1, 1])
    require(evaluate(extra)[0]["joint_squared_upper"] == "6", "storage and loop")
    changes = (("eta", [0, 1]), ("eta", [-1, 1]), ("storage", [-1, 0]),
               ("M", [[1, -1], [0, 3]]), ("I", [[1]]), ("w", [1.0, 0]),
               ("edges", [[0, 1, 0]]), ("edges", [[0, 2, 1]]), ("edges", [[False, 1, 1]]),
               ("h", ["1/0"]), ("h", ["-1/2"]), ("p", [1, 0]))
    for name, invalid in changes:
        case = sample.copy()
        case[name] = invalid
        try:
            evaluate(case)
        except ValueError:
            continue
        raise ValueError(f"accepted modified {name}")
    generated_controls()
    print("Passed four rational examples, 36 generated controls and", len(changes), "rejections")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, nargs="?")
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--threshold", help="emit a single frozen pressure-only input for the Lean CLI")
    action.add_argument("--test", action="store_true")
    args = parser.parse_args()
    try:
        if args.test:
            require(args.input is None, "--test takes no file")
            return controls()
        data = json.loads((args.input or DEMO).read_text(encoding="utf-8"), object_pairs_hook=unique)
        if args.threshold is not None:
            print(emit(data, args.threshold))
        else:
            print(json.dumps(evaluate(data)[0], indent=2))
    except (ValueError, OSError) as e:
        parser.error(str(e))


if __name__ == "__main__":
    main()
