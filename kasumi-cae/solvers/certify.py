"""Recheck a single affine graph projection, without a reference solve.

All input floats are treated as their exact binary values. Integer fluxes
on a tree witness the remaining primal and dual loads. A sparse solver is
useful for finding small witnesses. Its accuracy is never a premise.
"""

from __future__ import annotations

import json
from collections import deque
from fractions import Fraction
from itertools import combinations
from math import factorial, inf, isqrt, lcm, nextafter
from pathlib import Path

import numpy as np

from .orientation import check_faces, conforming
from .reaction import force_loads


def _require(valid, text):
    if not valid:
        raise ValueError(text)


def _bits(values):
    return max(
        (float(t).as_integer_ratio()[1].bit_length() - 1 for t in values.flat),
        default=0,
    )


def _ints(array, scale, exact=True):
    out = []
    for t in array.flat:
        a, b = float(t).as_integer_ratio()
        if scale % b:
            _require(not exact, "Certificate lattice is too coarse")
            out.append((a * scale + b // 2) // b)
        else:
            out.append(a * (scale // b))
    return out


def _sub(a, b):
    return [x - y for x, y in zip(a, b, strict=True)]


class Graph:
    """A reservoir is used for every open end. Its potential is zero."""

    def __init__(self, data, *, moments=False):
        raw, stored, weight = data["raw"], data["stored"], data["weight"]
        idx, sign, free = data["face"], data["sign"], data["free"]
        nodes, velocity, body = data["nodes"], data["velocity"], data["body"]
        _require(
            all(
                a.dtype == np.float64
                for a in (velocity, raw, stored, weight, data["pressure"])
            ),
            "The graph requires binary64 input",
        )
        _require(
            velocity.ndim == 2 and velocity.shape[1] in (2, 3),
            "Unexpected velocity dimension",
        )
        self.d = d = velocity.shape[1]
        self.n = n = len(idx)
        _require(
            n > 0
            and nodes.shape == (n, (d + 1) * (d + 2) // 2)
            and nodes.min() >= 0
            and nodes.max() < len(velocity),
            "Invalid element nodes",
        )
        _require(
            body.ndim == 1 and np.all((body >= 0) & (body < len(velocity))),
            "Invalid body",
        )
        _require(
            sign.shape == idx.shape == (n, d + 1)
            and np.all(abs(sign) == 1)
            and idx.min() >= 0
            and idx.max() < len(raw),
            "Invalid incidence",
        )
        _require(
            raw.ndim == 1
            and stored.shape == weight.shape == free.shape == raw.shape
            and free.dtype == np.bool_
            and np.all(raw[~free] == stored[~free])
            and np.all(weight > 0),
            "Prescribed flux or face weight is invalid",
        )
        _require(
            all(np.issubdtype(a.dtype, np.integer) for a in (nodes, body, sign, idx)),
            "Non-integer connectivity",
        )
        _require(
            all(
                np.isfinite(a).all()
                for a in (velocity, raw, stored, weight, data["pressure"])
            ),
            "Nonfinite certificate data",
        )
        _require(data["pressure"].shape == (n,), "Unexpected pressure dimension")
        idx = idx.astype(np.intp, copy=False)
        conforming(nodes, d)
        check_faces(nodes, d, idx)
        k = idx.ravel()
        s = sign.ravel()
        count = np.bincount(k, minlength=len(raw))
        _require(
            np.all((count == 1) | (count == 2))
            and np.all(free[count == 2])
            and np.all(np.bincount(k[s == 1], minlength=len(raw)) == 1),
            "Invalid graph orientation",
        )
        # A boundary term in the skew weak form can change on free
        # exterior faces. A body test function must vanish there.
        if len(body):
            mask = np.zeros(len(velocity), dtype=bool)
            mask[body] = True
            local = [(i,) for i in range(d + 1)] + list(combinations(range(d + 1), 2))
            for side in range(d + 1):
                f = idx[:, side]
                exposed = free[f] & (count[f] == 1)
                trace = [k for k, ids in enumerate(local) if side not in ids]
                _require(
                    not np.any(mask[nodes[exposed][:, trace]]),
                    "Body test overlaps an open boundary",
                )
        vertices = np.repeat(np.arange(n), d + 1)
        left = np.empty(len(raw), int)
        right = np.full(len(raw), n)
        left[k[s == 1]] = vertices[s == 1]
        right[k[s == -1]] = vertices[s == -1]
        self.L = left[free].tolist()
        self.R = right[free].tolist()
        _require(all(i != j for i, j in zip(self.L, self.R)), "Self-loop")
        # Retain the *actual* P2-to-RT subtraction as a separate stage.
        # In stored units, (raw+lift)-stored need not be zero.
        lifted = data.get("lift", stored - raw)
        _require(
            lifted.dtype == np.float64
            and lifted.shape == raw.shape
            and np.isfinite(lifted).all()
            and np.all(lifted[~free] == 0),
            "Invalid prescribed-face correction",
        )
        self.wden = 1 << _bits(weight[free])
        self.w = _ints(weight[free], self.wden)
        # P is the common denominator of scalar potentials and force
        # responses. F is the denominator of flows. S scales all reported
        # inner products, with 96 guard bits for non-dyadic divisions.
        exponent = max(
            192,
            _bits(velocity),
            _bits(raw),
            _bits(stored),
            _bits(lifted),
            _bits(data["pressure"]),
        )
        self.P = (1 << exponent) * (2 * factorial(d + 4))
        self.moments = moments
        if moments:
            from .moments import integrated

            # R = exact P2 face moments. A second comparison retains W
            # and the installed change, including on prescribed faces.
            if "points" not in data or "lift" not in data:
                raise ValueError(
                    "The P2 audit requires coordinates and the actual subtraction"
                )
            R, scale = integrated(data, data["points"])
            self.P = lcm(self.P, scale)
        self.F = self.P * self.wden
        self.shift = 96
        self.S = (self.F * self.P) << self.shift
        origin = _ints(raw, self.F)
        change = _ints(lifted[free], self.F)
        self.goals = force_loads(nodes, body, velocity, idx, sign, free, self.P)
        self.midpoints = None
        if moments:
            if self.goals:
                from .ties import alternatives

                ids = np.flatnonzero(free).tolist()
                self.midpoints = alternatives(
                    ids,
                    (origin[i] for i in ids),
                    _ints(stored[free], self.F),
                    change,
                    lifted[free],
                    self.F,
                    self.goals,
                    self.shift,
                )
            exact = [x * (self.F // scale) for x in R]
            self.max_input = max(map(abs, _sub(origin, exact)))
            origin = exact
        origin = np.array(origin, dtype=object)
        self.raw = origin[free].tolist()
        if moments:
            self.v = [x + y for x, y in zip(self.raw, change, strict=True)]
        else:
            self.v = _ints(stored[free], self.F)
        self.write = _sub(change, _sub(self.v, self.raw))
        self.b = [0] * n
        for i, t in zip(left[~free].tolist(), origin[~free], strict=True):
            self.b[i] -= t
        self.p = _ints(data["pressure"], self.P)
        self.tree = self._tree()

    def _tree(self):
        adj = [[] for i in range(self.n + 1)]
        for k, (i, j) in enumerate(zip(self.L, self.R)):
            adj[i].append((j, k, -1))
            adj[j].append((i, k, 1))
        q = deque([self.n])
        seen = {self.n}
        order = []
        while q:
            i = q.popleft()
            for j, k, sign in adj[i]:
                if j not in seen:
                    order.append((j, i, k, sign))
                    q.append(j)
                    seen.add(j)
        _require(len(order) == self.n, "Outlet missing from a component")
        return order[::-1]

    def B(self, x):
        _require(len(x) == len(self.w), "Invalid flow length")
        y = [0] * (self.n + 1)
        for i, j, t in zip(self.L, self.R, x):
            y[i] += t
            y[j] -= t
        return y[:-1]

    def J(self, x):
        _require(len(x) == self.n, "Invalid potential length")
        v = [*x, 0]
        return [(v[i] - v[j]) * w for i, j, w in zip(self.L, self.R, self.w)]

    def route(self, r):
        y = [*r, 0]
        f = [0] * len(self.w)
        for i, j, k, sign in self.tree:
            y[j] += y[i]
            f[k] = sign * y[i]
        _require(self.B(f) == r, "Invalid flow witness")
        return f

    def dot(self, a, b):
        return sum(x * y for x, y in zip(a, b, strict=True)) << self.shift

    def bil(self, a, b):
        lo = rounds = 0
        for x, y, w in zip(a, b, self.w, strict=True):
            if x and y:
                u, v = divmod((x * y) << self.shift, w)
                lo += u
                rounds += int(v != 0)
        return lo, lo + rounds

    def dual_data(self):
        goals = [[w * x for w, x in zip(self.w, l)] for l in self.goals]
        return [self.b, _sub(self.B(self.v), self.b)] + [self.B(l) for l in goals]

    def residual(self, psi):
        q = _sub(self.raw, self.J(psi))
        return q, _sub(self.B(q), self.b)

    def record(self, corrections):
        # Saved potentials may be very inaccurate. Rebuild all loads
        # independently of the floating-point solver that supplied them.
        loads = self.dual_data()
        _require(
            corrections.ndim == 3
            and corrections.shape[1:] == (self.n, 1 + len(loads))
            and 1 <= len(corrections) <= 8
            and np.isfinite(corrections).all(),
            "Invalid pressure witnesses",
        )
        dual = [[0] * self.n for _ in loads]
        psi = self.p.copy()
        for block in corrections:
            for j, v in enumerate([psi, *dual]):
                term = _ints(block[:, j], self.P, False)
                for i, t in enumerate(term):
                    v[i] += t
        q, r = self.residual(psi)
        h = self.route(r)
        k, remainder, *other = [
            self.route(_sub(b, self.B(self.J(z)))) for b, z in zip(loads, dual)
        ]
        e = _sub(self.v, q)
        labels = ["twice_kinetic", "error_squared"] + [
            "force_" + s for s in "xyz"[: len(other)]
        ]
        E = self.bil(self.v, self.v)
        Q = self.bil(q, q)
        d = 2 * self.dot(dual[0], r)
        base = [(E[0] - Q[1] + d, E[1] - Q[0] + d), self.bil(e, e)]
        # B e = Bv - b - r. Route Bv-b once so that the error
        # squared has response -h+2*remainder, including arbitrary writes.
        off = 2 * self.dot(dual[1], r)
        base[1] = tuple(x + off for x in base[1])
        for l, z in zip(self.goals, dual[2:]):
            t = self.dot(l, e) + self.dot(z, r)
            base.append((t, t))
        responses = [
            [t + 2 * x for t, x in zip(h, k)],
            [2 * x - t for t, x in zip(h, remainder)],
        ] + other
        # Keep exact +/- duplicates as aliases. Otherwise rounding off
        # individual Gram entries destroys exact cancellation.
        aliases = []
        for i, row in enumerate(responses):
            for j in range(i):
                if row == responses[j]:
                    aliases.append([j, 1])
                    break
                if all(a == -b for a, b in zip(row, responses[j])):
                    aliases.append([j, -1])
                    break
            else:
                aliases.append([i, 1])
        rows = [h] + responses
        gram = [
            [self.bil(a, b) if i <= j else None for j, b in enumerate(rows)]
            for i, a in enumerate(rows)
        ]
        offsets = [0, 0] + [self.dot(l, self.write) for l in self.goals]
        result = {
            "lift_offsets": [str(x) for x in offsets],
            "scale": str(self.S),
            "labels": labels,
            "aliases": aliases,
            "bases": [[str(i), str(j)] for i, j in base],
            "gram": [
                [None if a is None else [str(a[0]), str(a[1])] for a in row]
                for row in gram
            ],
            "fixed_input": "one_frozen_graph",
        }
        if self.moments:
            installed = _sub(self.v, self.raw)
            result.update(
                fixed_input="integrated_p2_with_stored_change",
                written_rt=[str(self.dot(l, installed)) for l in self.goals],
                midpoints=self.midpoints,
                max_input_numerator=str(self.max_input),
                max_cell_numerator=str(max(map(abs, loads[1]))),
                denominator=str(self.F),
            )
        return result

    def improve(self, solver, rounds):
        """One factorization, multiple residual right-hand sides.

        The supplied primal pressure is used as the initial guess.
        All updates refine witnesses only, never the written field.
        """
        loads = self.dual_data()
        dual = [[0] * self.n for _ in loads]
        psi = self.p.copy()
        blocks = []
        for step in range(rounds):
            rhs = [self.residual(psi)[1]]
            rhs.extend(_sub(b, self.B(self.J(z))) for b, z in zip(loads, dual))
            block = solver(np.array([[x / self.F for x in c] for c in rhs]).T)
            for j, v in enumerate([psi, *dual]):
                for i, t in enumerate(_ints(block[:, j], self.P, False)):
                    v[i] += t
            blocks.append(block)
        return np.array(blocks)


def contrast(record, coefficients, *, lift=False):
    """Exact endpoints for an integer combination of the archived readings."""
    labels = record["labels"]
    _require(
        set(coefficients).issubset(labels)
        and all(type(x) is int for x in coefficients.values()),
        "Unknown response or non-integer contrast",
    )
    c = [coefficients.get(k, 0) for k in labels]
    S = int(record["scale"])
    gram = record["gram"]
    lo = hi = var = 0

    def interval(v, m):
        a, b = (int(t) * m for t in v)
        return min(a, b), max(a, b)

    for i, m in enumerate(c):
        a, b = interval(record["bases"][i], 2 * m)
        offset = 2 * m * int(record["lift_offsets"][i]) if lift else 0
        lo += a + offset
        hi += b + offset
    weights = [0] * len(c)
    for m, (j, sign) in zip(c, record["aliases"]):
        weights[j] += m * sign
    c = weights
    for i, m in enumerate(c):
        x, y = interval(gram[0][i + 1], m)
        lo += x
        hi += y
        for j in range(i, len(c)):
            var += interval(gram[i + 1][j + 1], m * c[j] * (2 if i != j else 1))[1]
    rad = int(gram[0][0][1]) * var
    _require(rad >= 0, "Invalid Gram enclosure")
    width = isqrt(rad)
    width += int(width * width < rad)
    return Fraction(lo - width, 2 * S), Fraction(hi + width, 2 * S)


def summary(record, *, lift=False):
    out = {}
    for label in record["labels"]:
        a, b = contrast(record, {label: 1}, lift=lift)
        lo = nextafter(float(a), -inf) if a else 0.0
        hi = nextafter(float(b), inf) if b else 0.0
        out[label] = [lo, hi]
    return out


def displayed(report, other):
    out = summary(report)
    out.update(
        {
            "lift_" + k: v
            for k, v in summary(report, lift=True).items()
            if k.startswith("force_")
        }
    )
    if other is not None:
        out.update(
            {"p2_" + k: v for k, v in summary(other).items() if k.startswith("force_")}
        )
        for name in ("max_input", "max_cell"):
            x = Fraction(int(other[name + "_numerator"]), int(other["denominator"]))
            out["p2_" + name] = [
                nextafter(float(x), -inf) if x else 0.0,
                nextafter(float(x), inf) if x else 0.0,
            ]
    return out


def archive(case, folder, *, moments=True, parameters=None):
    """Record all graph inputs and the small exact Gram enclosure."""
    a, g = case.faces, case.g
    data = {
        "nodes": g.nodes,
        "body": g.bnodes.get("body", np.array([], np.int32)),
        "velocity": case.u,
        "raw": case.raw,
        "stored": case.f,
        "lift": case.change,
        "weight": a.W,
        "face": a.idx,
        "sign": a.sign.astype(np.int8),
        "free": a.free,
        "pressure": case.psi,
    }
    system = Graph(data)
    corrections = system.improve(a.solver.solve, 2)
    report = system.record(corrections)
    other = None
    recovered = {}
    if moments:
        data["points"] = g.points
        # Reuse both prior witness blocks, even though the new right-hand
        # sides differ. The new residual is checked on the integer lattice.
        integrated = Graph(data, moments=True)
        other = integrated.record(corrections)
        if parameters is not None:
            from .recovery import axes

            recovered = axes(other, parameters)
        (Path(folder) / "moments.json").write_text(json.dumps(other, indent=2) + "\n")
    np.savez_compressed(Path(folder) / "projection.npz", **data, witness=corrections)
    (Path(folder) / "projection.json").write_text(json.dumps(report, indent=2) + "\n")
    return displayed(report, other), recovered


def replay(folder, *, moments=False):
    folder = Path(folder)
    with np.load(folder / "projection.npz", allow_pickle=False) as data:
        system = Graph(data, moments=moments)
        report = system.record(data["witness"])
    file = "moments.json" if moments else "projection.json"
    _require(
        report == json.loads((folder / file).read_text()),
        "The Gram enclosure disagrees with the archived data",
    )
    return report


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(
        description="Inspect a saved KASUMI graph without solving the PDE."
    )
    parser.add_argument("folder")
    parser.add_argument("--force", nargs="+", type=int, metavar="C")
    stages = parser.add_mutually_exclusive_group()
    stages.add_argument(
        "--moments",
        action="store_true",
        help="Compare the applied change using exact P2 face integration",
    )
    stages.add_argument(
        "--lift", action="store_true", help="Include the subtraction before RT lifting"
    )
    args = parser.parse_args()
    result = replay(args.folder, moments=args.moments)
    print(json.dumps(summary(result, lift=args.lift), indent=2))
    if args.force:
        keys = result["labels"][2:]
        a, b = contrast(
            result, dict(zip(keys, args.force, strict=True)), lift=args.lift
        )
        print("Decimal approximation", float(a), float(b))
        print("Exact endpoints in dimensionless force units", a, b)
        if args.moments:
            from .recovery import recover

            print(
                "Ideal RT term in dimensionless units",
                json.dumps(recover(result, args.force)),
            )
