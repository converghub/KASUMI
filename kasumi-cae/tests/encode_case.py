"""Encode one archived graph/lift sign witness verbatim as a Lean term."""

import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from solvers.certify import Graph, _ints, _sub, contrast, replay


def fixture(directory, drag=False):
    proof = replay(directory)
    weights = {"force_x": 1 if drag else 3, "force_y": 0 if drag else -1}
    first = contrast(proof, weights)
    second = contrast(proof, weights, lift=True)
    if not (first[0] > 0 and second[1] < 0):
        raise ValueError("The selected contrast does not witness the reversal")
    with np.load(Path(directory) / "projection.npz", allow_pickle=False) as data:
        g = Graph(data)
        inc = _ints(data["lift"][data["free"]], g.F)
        p = g.p.copy()
        z = [0] * g.n
        for block in data["witness"]:
            for i, t in enumerate(_ints(block[:, 0], g.P, False)):
                p[i] += t
            for j, c in enumerate(weights.values(), start=3):
                for i, t in enumerate(_ints(block[:, j], g.P, False)):
                    z[i] += c * t
    l = g.goals[0] if drag else [3 * x - y for x, y in zip(*g.goals)]
    _, r = g.residual(p)
    h = g.route(r)
    y = _sub([w * a for w, a in zip(g.w, l)], g.J(z))
    m = g.route(g.B(y))
    arrays = {
        "w": g.w,
        "u": g.raw,
        "v": g.v,
        "change": inc,
        "l": l,
        "b": [*g.b, -sum(g.b)],
        "p": [*p, 0],
        "z": [*z, 0],
        "h": h,
        "m": m,
    }
    return g, arrays


def lean(directory, drag=False):
    g, v = fixture(directory, drag)
    n, m = g.n + 1, len(g.L)
    src = [
        "import CaseForceEval",
        "",
        "/-! A binary64 cylinder computation. The exterior is vertex " + str(g.n) + ".",
        "Flux unit 1/"
        + str(g.F)
        + ". Coefficient and pressure unit 1/"
        + str(g.P)
        + ".",
        "The conductance denominator is " + str(g.wden) + ".",
        "The coefficient vector applies to three times drag minus lift. -/",
        "namespace Kasumi.CaseForce",
        "open Kasumi.PressureWork",
        "",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 1600000",
        "",
        f"def cylinder : Input (Fin {n}) (Fin {m}) where",
        "  inc := { src := fun e => (["
        + ",".join(map(str, g.R))
        + f"] : List (Fin {n}))[e.val]!",
        "           dst := fun e => (["
        + ",".join(map(str, g.L))
        + f"] : List (Fin {n}))[e.val]! }}",
    ]
    for key, a in v.items():
        src.extend(
            [
                "  " + key + " := fun i => ([",
                ",\n".join("    " + str(t) for t in a),
                "  ] : List ℤ)[i.val]!",
            ]
        )
    src.extend(
        [
            "",
            "theorem positive : testWeights cylinder = true := by decide +kernel",
            "theorem feasible : testFlow cylinder = true := by decide +kernel",
            "theorem adjoint_load : testLoad cylinder = true := by decide +kernel",
            "theorem separates : testSign cylinder = true := by decide +kernel",
            "",
            "theorem cylinder_reversal :",
            "    let c := cylinder",
            "    let hw := accept_weights cylinder positive",
            "    B (model c hw) (exact c hw) = vec c.b ∧",
            "    (∀ f, B (model c hw) f=vec c.b →",
            "      (sqN (R (model c hw)) (vec c.u-f) ≤ sqN (R (model c hw)) (vec c.u-exact c hw) ↔",
            "        exact c hw=f)) ∧",
            "    0 < before c hw ∧ after c hw < 0 :=",
            "  certified cylinder (accept_weights cylinder positive)",
            "    (accept_flows cylinder feasible adjoint_load) (accept_sign cylinder separates)",
            "",
            "end Kasumi.CaseForce",
        ]
    )
    src += [
        "#print axioms Kasumi.CaseForce." + n
        for n in (
            "positive",
            "feasible",
            "adjoint_load",
            "separates",
            "cylinder_reversal",
        )
    ]
    text = "\n".join(src) + "\n"
    if drag:
        text = text.replace("Kasumi.CaseForce", "Kasumi.CaseForce.Drag")
        text = text.replace("three times drag minus lift", "drag alone")
    return text


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder")
    parser.add_argument(
        "--drag", action="store_true", help="Encode the pure drag witness"
    )
    args = parser.parse_args()
    print(lean(args.folder, args.drag), end="")
