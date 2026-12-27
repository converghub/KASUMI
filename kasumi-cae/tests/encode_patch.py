"""Emit the P2 geometry and the second primal flow. No sign decision here."""

from pathlib import Path

import numpy as np
from encode_case import fixture

from solvers.certify import Graph, _ints, _sub, replay


def vector(name, values, t):
    return (
        f"def {name} (i : Fin {len(values)}) : {t} := ([\n  "
        + ",\n  ".join(map(str, values))
        + f"\n] : List ({t}))[i.val]!\n"
    )


def emit(folder):
    replay(folder, moments=True)
    stored, c = fixture(folder, True)
    with np.load(Path(folder) / "projection.npz", allow_pickle=False) as f:
        d = dict(f)
    g = Graph(d, moments=True)
    if (
        (g.n, len(g.L), len(d["points"])) != (40, 45, 118)
        or g.P != stored.P
        or g.F != stored.F
    ):
        raise ValueError("Unexpected patch")
    _, r = g.residual(c["p"][:-1])
    h = g.route(r)
    b = _sub(g.b, g.B(g.raw))
    coords = _ints(d["points"], 2**107)
    velocity = _ints(d["velocity"], 2**56)
    tag = set(d["body"].tolist())
    out = [
        "import CaseForceCell",
        "",
        "/-! Nodal snapshot of the drag case. Position unit 2⁻¹⁰⁷, velocity unit 2⁻⁵⁶.",
        "The last column of each node is the body test value. -/",
        "namespace Kasumi.CaseForce.Patch.Snapshot",
        "",
    ]
    for i in range(len(d["points"])):
        v = [*coords[2 * i : 2 * i + 2], *velocity[2 * i : 2 * i + 2], int(i in tag)]
        out.append(f"def n{i} : Node := ⟨" + ", ".join(map(str, v)) + "⟩")
    out.append("")
    tris = ["⟨" + ", ".join("n" + str(i) for i in cell) + "⟩" for cell in d["nodes"]]
    out.append(vector("tri", tris, "Tri"))

    def side(f, sign):
        at = np.argwhere((d["face"] == f) & (d["sign"] == sign))
        if not len(at):
            return "none"
        i, j = at[0]
        return f"({i}, {j})"

    active = np.flatnonzero(d["free"])
    out.append(vector("plus", [side(f, 1) for f in active], "Fin 40 × Fin 3"))
    neg = [side(f, -1) for f in active]
    out.append(
        vector(
            "minus",
            ["some " + p if p != "none" else p for p in neg],
            "Option (Fin 40 × Fin 3)",
        )
    )
    out.append(vector("demand", [*b, -sum(b)], "ℤ"))
    out.append(vector("route", h, "ℤ"))
    out.extend(
        [
            "theorem total_demand : (∑ i, demand i) = 0 := by",
            "  rw [←total_eq]",
            "  decide +kernel",
            "",
            "end Kasumi.CaseForce.Patch.Snapshot",
            "#print axioms Kasumi.CaseForce.Patch.Snapshot.total_demand",
        ]
    )
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    import sys

    print(emit(sys.argv[1]), end="")
