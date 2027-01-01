"""Elastic response with global thermal feedback switched off in both runs.

From kasumi-cae: build/runtime/bin/python -B -m tests.study_sweep
"""

import json
from fractions import Fraction as Q

from solvers.coupled_grid import SOLID
from solvers.sweep import compare, parameters, witness
from solvers.sweep_box import BITS
from solvers.sweep_mesh import build
from solvers.sweep_state import State


def contrast(n, denominator):
    p = parameters() | {"grid": n}
    mesh = build(p)
    steps = 3 * denominator // 32
    stiff = State(mesh, p, denominator, Q(1, 2), Q(0))
    soft = State(mesh, p | {"modulus": 0}, denominator, Q(1, 2), Q(0))
    for _ in range(steps):
        stiff.advance()
        soft.advance()
    tests = compare(stiff, soft)
    # Eliminate all triple lines, even a lone common vertex.
    clean = [
        3 * i + 1
        for i in mesh.surface
        if all(mesh.phase[t] != SOLID for t, _ in stiff.inc[i])
    ]
    tests["away"] = witness(clean, stiff.q, soft.q)
    return {
        "parameters": p,
        "speed": "1/2",
        "gain": "0",
        "denominator": denominator,
        "steps": steps,
        "solid_tetrahedra": mesh.phase.count(SOLID),
        "surface_nodes_away": len(clean),
        "stiff": stiff.report()[0],
        "soft": soft.report()[0],
        "witness": tests,
    }


if __name__ == "__main__":
    print(
        json.dumps(
            {
                "bits": BITS,
                "study": [
                    contrast(n, d) for n, d in [(4, 64), (4, 128), (8, 64), (8, 128)]
                ],
            },
            allow_nan=False,
            sort_keys=True,
            indent=2,
        )
    )
