"""Render the median-margin comparison from integer masses."""

from pathlib import Path
import json
import argparse
from emit_tide import stats, find_guess, decision, common, footer, exact

HERE = Path(__file__).resolve().parent


def render():
    v = json.loads((HERE / "tide.json").read_text())
    v.update(json.loads((HERE / "spread.json").read_text()))
    m, k, q, t, a, c, mean, u, J, L, fee, eps, scale, A, B, C = stats(v)
    D = exact(269 * c, scale)
    w = v["width"]
    s = v["prior"]
    start, actions = find_guess(s, q, k, w)
    rows = ",\n   ".join(f"⟨{x},{t}⟩" for x, t in s)
    prefix = common("Card", ["DeepFloorAdvantage"]).replace(
        "emit_tide.py", "emit_spread.py"
    )
    src = (
        prefix
        + f"""
open Extra.Multi
def prior : Book :=
  [{rows}]

def guess (i : ℕ) : ℕ :=
  {decision(actions)}

theorem within : ∀ b ∈ prior, b.x ≤ 2*{m} ∧ {q}+b.x+{k} ≤ 10240 := by
  simp [prior]

theorem comparison : Spread.verify 10240 {q} {k} {start} {w} {m}
    {A} {B} {C} {D} prior guess = true := by
  decide +kernel

theorem test {{D : Plan}} (hr : Supply D ({fee}))
    (hx : intercept D = {a}) (hy : rise D = {c})
    (hz : ∀ x ≤ 2*{m}, |drift 128 80 ({q}+x)| ≤ D.z) :
    ¬ RandomCan (unitGrid (2*512) (2*512)) (slab (2*512) (2*512) 512) {k} ({eps}) := by
  apply advantage (n:={t}) (v:={mean}) (u:={u}) (J:={J}) (L:={L})
    (scale:={scale}) hr hx hy _ _ hz _ _ _ _ _ _ _ _ _ _ within _ _ _ _ _ _ comparison
  all_goals norm_num [averageWeight]
"""
        + footer("Card", "comparison", "test")
    )
    return {"DeepFloorExperiment.lean": src}


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--export", type=Path)
    opts = ap.parse_args()
    if opts.export:
        opts.export.mkdir(exist_ok=False)
    for name, s in render().items():
        if opts.export:
            (opts.export / name).write_text(s)
        else:
            assert (HERE.parents[1] / "formal" / name).read_text() == s
    print("Posterior correction witness", "written" if opts.export else "matches")
