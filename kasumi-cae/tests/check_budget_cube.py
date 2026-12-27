"""Exhaustive verification of the minimum-change query on cube-x.

Run with PYTHONPATH=. build/runtime/bin/python -W error tests/check_budget_cube.py
from kasumi-cae. Obtain exact face rates and reactions from the separate
rational integration and direct solve in research/examples/check_force_write.py.
"""

import hashlib
import sys
from fractions import Fraction
from itertools import product
from math import gcd
from pathlib import Path

import numpy as np

from solvers import certify
from solvers.recovery import recover
from solvers.ties import sensitivity


def directions():
    """Primitive triples of max absolute component at most two, up to sign."""
    for row in product(range(-2, 3), repeat=3):
        if gcd(*row) == 1 and next(i for i in row if i) > 0:
            yield row


def alternate(record, mask):
    """Rebase the table at the chosen starting field.

    At an already substituted face the available modification now has
    the opposite sign. All unchanged faces retain their original effects.
    """
    entries = record["midpoints"]["rows"]
    rows = []
    for bit, (face, *loads) in enumerate(entries):
        sign = -1 if (mask >> bit) & 1 else 1
        rows.append([face, *[str(sign * int(q)) for q in loads]])
    return {"midpoints": {"state": "nearest", "rows": rows}, "scale": record["scale"]}


def minimum(start, labels):
    """Independent exhaustive count in Hamming distance."""
    return min(
        (
            (start ^ m).bit_count()
            for m, value in enumerate(labels)
            if value != labels[start]
        ),
        default=None,
    )


def check_result(start, archive, field, labels, result, kind):
    best = minimum(start, labels)
    if best is None:
        assert result["state"] == "stable", (start, kind, result)
        return best
    assert result["state"] == "changes" and best == result["minimum"], (
        start,
        kind,
        best,
        result,
    )
    faces = result["faces"]
    assert len(set(faces)) == len(faces) == best
    mask = sum(1 << archive.index(i) for i in faces)
    end = start ^ mask
    assert Fraction(result["endpoint"]) == field[end]
    assert labels[end] != labels[start]
    if kind == "word":
        assert result["hex"] == labels[end]
    return best


def fingerprint(files):
    return {p: hashlib.sha256(p.read_bytes()).hexdigest() for p in files}


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    solvers = Path(certify.__file__).resolve().parent
    research = solvers.parents[1] / "research"
    sys.path.insert(0, str(research / "examples"))
    import check_force_write as direct

    case = research / "records/force-write/cube-x/projection.npz"
    files = [
        case,
        Path(direct.__file__),
        *(solvers / name for name in ("ties.py", "recovery.py", "certify.py")),
    ]
    before = fingerprint(files)

    # The independent path uses no pressure witness or error interval.
    data = direct.load_mesh(case)
    graph = direct.assemble(data)
    solution = direct.exact_solution(graph)
    choices = direct.Choices(data, graph)
    archive = [graph.free[i] for i in choices.ties]
    assert len(archive) == 7
    values = [
        tuple(direct.dot(load, choices.field(m)) for load in graph.loads)
        for m in range(128)
    ]
    ideal = tuple(direct.dot(load, solution) for load in graph.loads)

    # Only the code under test receives the stored pressure witnesses.
    with np.load(case, allow_pickle=False) as source:
        record = certify.Graph(source, moments=True).record(source["witness"])
    entries = record["midpoints"]["rows"]
    assert [e[0] for e in entries] == archive
    scale = int(record["scale"])
    for i, row in enumerate(entries):
        assert tuple(Fraction(int(x), scale) for x in row[1:]) == tuple(
            u - v for u, v in zip(values[1 << i], values[0], strict=True)
        )
    print("All 21 coefficient effects matched.")

    tables = [alternate(record, m) for m in range(128)]
    checks = 0
    for direction in directions():
        target = direct.dot(ideal, direction)
        field = [direct.dot(x, direction) for x in values]
        words = [float(q).hex() for q in field]
        errors = [x - target for x in field]
        signs = [(q > 0) - (q < 0) for q in errors]
        # None of the 49 x 128 scalar readings is exactly ideal.
        assert all(signs)
        solved = recover(record, list(direction))
        low, high = map(Fraction, solved["interval"])
        assert low <= target <= high
        for m, table in enumerate(tables):
            units = field[m] * scale
            assert units.denominator == 1
            result = sensitivity(
                table, direction, Fraction(1), int(units), (low, high), float(field[m])
            )
            if m == 0:
                assert result == solved["nearest"]
            assert tuple(map(Fraction, result["range"])) == (min(field), max(field))
            for kind, labels in [("word", words), ("reversal", signs)]:
                checks += 1
                best = check_result(m, archive, field, labels, result[kind], kind)
                if m == 0 and sum(map(abs, direction)) == 1:
                    print(
                        direction,
                        kind,
                        best,
                        result[kind].get("faces"),
                        result[kind].get("hex"),
                    )
    assert before == fingerprint(files), "Input changed during the check"
    assert checks == 12544
    print(
        f"PASS {checks} minimum-change decisions across 49 directions and 128 starting fields."
    )


if __name__ == "__main__":
    main()
