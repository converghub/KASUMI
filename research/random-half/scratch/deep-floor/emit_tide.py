#!/usr/bin/env python3
"""Render the checked Tide data with standard-library Python.

Shares the row codec and five-band receipt template with ../extra-lower/emit.py.
No part of the Lean proof invokes or trusts this script.
"""

from fractions import Fraction
from pathlib import Path
import argparse
import json

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
h, w = 128, 80
z = None

if not __debug__:
    raise RuntimeError("Run without -O")


def rat(x):
    return str(Fraction(x))


def load():
    return archive["core"]


def layout():
    return archive


generated = {}


def unit(name, source):
    key = "DeepFloor" + name + ".lean"
    assert key not in generated
    generated[key] = source.rstrip() + "\n"


def common(name, imports):
    return (
        "".join("import " + part + "\n" for part in imports)
        + f"""
-- Reproduced by scratch/deep-floor/emit_tide.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.{name}
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000
"""
    )


def footer(name, *theorems):
    n = "Kasumi.Grid.Deep.Tide." + name
    return (
        "\nend "
        + n
        + "\n"
        + "".join("#print axioms " + n + "." + t + "\n" for t in theorems)
    )


def pack(rows):
    encoded = []
    for row in rows:
        assert min(row) >= 0 and max(row) < 2**32
        encoded.append(hex(sum(x << (32 * i) for i, x in enumerate(row))))

    def rec(lo, hi, k=0):
        if hi == lo + 1:
            return encoded[lo]
        mid = (lo + hi) // 2
        return (
            "(if y < "
            + str(mid)
            + " then\n"
            + " " * (k + 4)
            + rec(lo, mid, k + 1)
            + " else\n"
            + " " * (k + 4)
            + rec(mid, hi, k + 1)
            + ")"
        )

    return rec(0, len(rows))


def receipt(x, g, pr, h, w, Q, d, scale):
    r = Fraction(pr["R"]) * scale
    assert r.denominator == 1
    S, U, D, B = [pr[k] for k in ["S", "U", "D", "B"]]
    bb = f"""private def {x}B (j : ℕ) :=
  if j=0 then {B[0]} else if j=1 then {B[1]} else if j=2 then {B[2]} else
  if j=3 then {B[3]} else {B[4]}
"""
    return (
        "\n"
        + bb
        + f"""
private theorem {x}Check (j : ℕ) (hj : j ≤ 4) :
    totalCost {h} {w} {Q} {S} {U} {D} {g} j = {x}B j := by
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private def {x} : Receipt {h} {w} {Q} {g} ({r.numerator}/{scale}) ({Fraction(d)}) where
  S := {S}
  U := {U}
  D := {D}
  B := {x}B
  countB := {x}Check
  scale := by decide
  denom := by decide
  numer := by decide
  size := by decide
  tilt := by
    intro j hj
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
      norm_num [{x}B,Phase.gap]
"""
    )


def matrix(name, g):
    Q, J, d = [g[k] for k in ["Q", "J", "d"]]
    H, V = g["H"], g["V"]
    src = common(name, ["DeepFloorPermitWind"])
    src += f"""
private def rowsH (y : ℕ) : ℕ :=
  {pack(H)}

private def rowsV (y : ℕ) : ℕ :=
  {pack(V)}

def a : Grid := fun y x => (rowsH y >>> (32*x)) % 4294967296
def b : Grid := fun y x => (rowsV y >>> (32*x)) % 4294967296

private theorem incidence : shape {h} {w} {Q} {J} a b = true := by decide +kernel
private theorem evenness : Seal.mirroring {h} {w} a b = true := by decide +kernel
"""
    src += receipt("horizontal", "a", g["hg"], h, w, Q, d, 10**12)
    src += receipt("vertical", "b", g["vg"], h, w, Q, d, 10**12)
    X, Y = [f"{int(Fraction(g[i]['R']) * 10**12)}/1000000000000" for i in ["hg", "vg"]]
    src += f"""
def kernel : Kernel {h} {w} ({X}) ({Y}) {d} :=
  assemble horizontal vertical incidence (by decide) (by decide)

theorem reflected : Mirror kernel.H.weight kernel.V.weight :=
  Seal.mirror (a:=a) (b:=b) (Q:={Q}) rfl rfl evenness
"""
    unit(name, src + footer(name, "kernel", "reflected"))


def args(g):
    A = 1 + z
    U = Fraction(g["R"]) - Fraction(g["a"])
    V = Fraction(g["T"]) - Fraction(g["b"])
    return f"({A}) ({U}) ({V}) ({g['B']})"


def exponent(e, q):
    return f"""show Real.exp (-({e})) ≤ ({q}) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])"""


def active(name, g, j):
    m, k, d, fee = [j[i] for i in ["m", "k", "pr", "fee"]]
    Q = g["Q"]
    src = common(name, ["DeepFloor" + name])
    grid = f"(Seal.side {h} {w} {m} {k} a b)"
    M = f"(2*{Q}*({m}+{k}))"
    # The drift-dependent estimator of the exceptional mass reuses these receipts.
    src += receipt("arc" + str(m), grid, d, h, w, M, d["d"], 10**7).replace(
        f"private def arc{m} : Receipt", f"def arc{m} : Receipt"
    )
    t = f"({d['U']}/{d['D']})"
    src += f"""
theorem focus{m} :
    Slow.amount {h} {w} {M} {d["S"]} {d["U"]} {d["D"]} {grid} = {d["beta"]} := by
  decide +kernel

theorem line{m} : Gale.Line kernel {args(g)} {m} {k} ({fee}) := by
  have hκ := {exponent(d["radius"], d["κ"])}
  have hq := {exponent(d["d"], d["ext"])}
  refine Gale.line (a:=a) (b:=b) (Q:={Q}) (t:={t}) (κ:={d["κ"]})
    rfl rfl reflected (by decide) (by decide) arc{m} rfl
    (by norm_num [billRate]) ?_ ?_
  · exact Seal.focus (by decide) (by decide) (by decide) focus{m}
      (by norm_num) (by norm_num) hκ
  apply Gale.quote_exp (by norm_num) (by norm_num) hq (w:={j["w"]})
  · convert {exponent(j["nu"], j["w"])} using 1
    norm_num
  norm_num [Cup.factor]
"""
    unit(name + "Face" + str(m), src + footer(name, "line" + str(m)))


def table(name, g):
    L = g["L"]
    G = g["G"]
    src = common(name, ["DeepFloor" + name + "Face" + str(m) for m in range(L + 1)])
    rr = [i["fee"] for i in G]
    getter = "0"
    for j in reversed(range(L + 1)):
        getter = f"if i = {j} then {rr[j]} else\n    " + getter
    cases = " ∨ ".join("i=" + str(m) for m in range(L + 1))
    branches = "|".join("rfl" for m in range(L + 1))
    use = "\n".join("  · exact line" + str(m) for m in range(L + 1))
    X, Y = [f"{int(Fraction(g[i]['R']) * 10**12)}/1000000000000" for i in ["hg", "vg"]]
    src += f"""
private def prices (i : ℕ) : ℝ :=
    {getter}

theorem table : Gale.Table kernel {args(g)} {L} ({g["F"]}) := by
  refine Gale.table (u:=prices) ?_ (by norm_num [Finset.sum_range_succ,prices])
  intro i hi
  rcases (show {cases} by omega) with {branches}
{use}

theorem routing : Transit {h} {w} {L} ({1 + z}) (({X})+({g["B"]})) ({Y})
    (({g["R"]})+({g["B"]})) ({g["T"]}) (({g["q"]})-({g["B"]}))
    ({g["a"]}) ({g["b"]}) ({g["D"]}) ({g["C"]}) ({g["M"]}) where
  bank := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,({g["u"]}),?_,?_⟩ <;> norm_num
  signQ := by norm_num
  positive := by norm_num
  first := by norm_num
  length := by decide
  start := by decide
  endpt := by decide
  short := by norm_num
  turnH := by norm_num
  turnV := by norm_num
  upperH := by norm_num
  upperV := by norm_num
  sign := by norm_num
  bound := by norm_num
"""
    unit(name + "Table", src + footer(name, "table", "routing"))


def selector(vals):
    return "    " + "\n    ".join(
        [f"if i={i} then {v} else" for i, v in enumerate(vals) if v] + ["0"]
    )


def decision(f):
    def walk(i, j, d):
        if min(f[i:j]) == max(f[i:j]):
            return str(f[i])
        k = (i + j) // 2
        return (
            "("
            + f"if i<{k} then\n"
            + " " * (d + 4)
            + walk(i, k, d + 1)
            + " else\n"
            + " " * (d + 4)
            + walk(k, j, d + 1)
            + ")"
        )

    return walk(0, len(f), 0)


def exact(x, scale):
    r = Fraction(x) * scale
    assert r.denominator == 1
    return r.numerator


def stats(v):
    from math import lcm

    m, k, n = v["m"], v["k"], 10240
    q = 5120 - m
    t = (n - k) // 128
    a = Fraction(
        14 * sum(sum(u * (432 - 16 * i) for i, u in enumerate(x)) for x in v["X"]),
        v["den"],
    )
    c = Fraction(14 * sum(sum(x) for x in v["X"]), v["den"])
    mean = a + Fraction(81, 2) * c
    u = a + c * (t + 1) - Fraction(64 * t * (t + 1), n - k) * c
    J = 3360 * c
    L = Fraction(91, 15) * c
    fee = Fraction(v["fee"])
    eps = Fraction(v["error"])
    coeff = [eps + (m * mean + 2 * J - eps) * fee + L, mean * fee, u]
    scale = lcm(*(x.denominator for x in coeff))
    A, B, C = [int(x * scale) for x in coeff]
    return m, k, q, t, a, c, mean, u, J, L, fee, eps, scale, A, B, C


def data():
    c = load()
    a = layout()
    S = a["S"]
    m, k, q, t, base, rise, *_ = stats(a)

    def split(*keys):
        def val(v):
            for key in keys:
                v = v[key]
            return exact(v, S)

        return f"if j then {val(c['Inlet'])} else {val(c['Ocean'])}"

    src = common("Chart", ["DeepFloorChunks", "DeepFloorHarbor"])
    for j, name in enumerate(c):
        src += f"""
def x{name} (i : ℕ) : ℕ :=
{selector([max(0, v) for v in a["X"][j]])}

def y{name} (i : ℕ) : ℕ :=
{selector([max(0, -v) for v in a["X"][j]])}

def limit{name} (i : ℕ) : ℕ :=
{selector([exact(x["T"], S) for x in a["guides"][name]])}
"""
    src += f"""
def lengths (i : ℕ) : ℕ :=
{selector(a["il"])}

private def driftTable (i : ℕ) : ℕ :=
  {decision(a["F"])}

def record : Slate where
  X j := if j then xInlet else xOcean
  Y j := if j then yInlet else yOcean
  rawH j := {split("hg", "R")}
  rawV j := {split("vg", "R")}
  z := {a["z"]}
  S := {S}
  D := {a["den"]}
  n := {len(a["il"])}
  lengths := lengths
  bound j := if j then limitInlet else limitOcean
  R j := {split("R")}
  T j := {split("T")}
  M j := {split("M")}
  Q j := {split("q")}
  F := driftTable

private theorem checks0 : every record.testX 33 = true := by decide +kernel
"""
    for j in range(1, 16):
        src += f"""
private theorem checks{j} : every record.testX {33 + 32 * j} = true :=
  join_tests (l:=32) checks{j - 1} (by decide +kernel)
"""
    src += f"""
theorem valid : record.plan.Valid record.pressure :=
  record.valid (by decide) (by decide) (by decide) (by decide) checks15

theorem lower_term : intercept record.plan = {base} := by
  norm_num [intercept, Fintype.sum_bool, record, Slate.plan, xInlet, xOcean,
    yInlet, yOcean, Finset.sum_range_succ, startAt]

theorem slope_term : rise record.plan = {rise} := by
  norm_num [rise, Fintype.sum_bool, record, Slate.plan, xInlet, xOcean,
    yInlet, yOcean, Finset.sum_range_succ]

theorem range_bound (x : ℕ) (hx : x ≤ 2*{m}) : |drift 128 80 ({q}+x)| ≤ record.plan.z := by
  change |drift 128 80 ({q}+x)| ≤ ({a["z"]}:ℝ)/{S}
  have hh : (x:ℝ) ≤ 2*{m} := by exact_mod_cast hx
  norm_num [drift,abs_le]
  constructor <;> linarith only [hh,Nat.cast_nonneg (α:=ℝ) x]
"""
    unit(
        "Data",
        src + footer("Chart", "valid", "lower_term", "slope_term", "range_bound"),
    )


def guides(name, g):
    c = layout()
    Q = g["Q"]
    E = c["e"]
    il = c["il"]
    n = len(il)
    parts = []
    for first in range(0, n, 5):
        src = common(name, ["DeepFloor" + name, "LargeLowerArc"])
        suffix = name + "Guide" + str(len(parts))
        parts.append("DeepFloor" + suffix)
        for ix in range(first, min(n, first + 5)):
            l = il[ix]
            r = c["guides"][name][ix]
            S, U, D, B = (r[t] for t in ["S", "U", "D", "B"])
            src += f"""
private theorem coupon{ix} :
    totalCost {h} {w} ({Q}*{l}) {S} {U} {D} (arcGrid {w} {l} a) 0 = {B} := by
  decide +kernel

def anchor{ix} : Coupon {h} {w} {Q} {l} a ({exact(r["T"], c["S"])}/{c["S"]}) {E} where
  U := {U}
  D := {D}
  S := {S}
  B := {B}
  cost := coupon{ix}
  size := by decide
  numer := by decide
  denom := by decide
  scale := by decide
  length := by decide
  energy := by norm_num
  tilt := by norm_num
"""
        unit(suffix, src + footer(name, "anchor" + str(first)))
    src = common(name, ["DeepFloorData"] + parts)
    flag = "true" if name == "Inlet" else "false"
    cases = " ∨ ".join(f"j={i}" for i in range(n))
    br = "|".join(["rfl"] * n)
    src += f"""
open Kasumi.Grid.Deep.Tide.Chart

def survey : Survey kernel.H (record.plan.guide {flag}) {n} {E} where
  length := by
    intro j hj
    rcases (show {cases} by omega) with {br} <;> decide
  meter := by
    intro j
    change Probe (kernel.H.arc (record.lengths j.val)) ((record.bound {flag} j.val:ℝ)/record.S) {E}
"""
    for i in range(n - 1):
        src += f"""    by_cases h{i} : j.val = {i}
    · rw [h{i}]
      exact anchor{i}.probe (by decide) kernel rfl
"""
    i = n - 1
    src += f"""    have h{i} : j.val = {i} := by omega
    rw [h{i}]
    exact anchor{i}.probe (by decide) kernel rfl
"""
    unit(name + "Guide", src + footer(name, "survey"))


def exp_bound(v):
    from math import factorial

    p = sum(Fraction(v, 16) ** j / factorial(j) for j in range(10))
    y = Fraction(10**16, p**16)
    return Fraction(-(-y.numerator // y.denominator), 10**16)


def support():
    a = layout()
    c = load()
    I, O = c.values()
    S = a["S"]
    d = I["d"]
    e = a["e"]
    fee = Fraction(a["fee"])
    src = common(
        "Chart",
        [
            "DeepFloorData",
            "DeepFloorWind",
            "DeepFloorInletTable",
            "DeepFloorOceanTable",
        ],
    )
    src += f"""
abbrev fee : ℝ := {fee}

def family : Fleet record.plan {d} := by
  intro j
  cases j
  · exact Ocean.kernel
  exact Inlet.kernel
"""
    for name, g in c.items():
        R, T, q, M = [f"{exact(g[t], S)}/{S}" for t in ["R", "T", "q", "M"]]
        src += f"""
private def pass{name} :
    Pass {name}.kernel ({a["z"]}/{S}) ({R}) ({T}) ({q}) ({M}) where
  n := {g["L"]}
  a := {g["a"]}
  b := {g["b"]}
  B := {g["B"]}
  D := {g["D"]}
  C := {g["C"]}
  F := {g["F"]}
  pos := by norm_num
  free := by norm_num
  route := by convert {name}.routing using 1 <;> norm_num
  table := by
    rw [show (1:ℝ)+{a["z"]}/{S}={1 + z} by norm_num,
      show ({R}:ℝ)-{g["a"]}={Fraction(g["R"]) - Fraction(g["a"])} by norm_num,
      show ({T}:ℝ)-{g["b"]}={Fraction(g["T"]) - Fraction(g["b"])} by norm_num]
    exact {name}.table
"""
    src += f"""
def budget : ∀ j, Pass (family j) record.plan.z
    (record.plan.R j) (record.plan.T j) (record.pressure j) (record.plan.M j) := by
  intro j
  cases j
  · exact passOcean
  exact passInlet

theorem modest : price family budget {e} ≤ fee := by
  have hv := {exponent(d, exp_bound(d))}
  have ht := {exponent(e, exp_bound(e))}
  rw [price,Fintype.sum_bool]
  change 2 * (((128:ℕ):ℝ)*((80:ℕ):ℝ)*4*((294/1000)*Real.exp (-{d})) +
    (({len(a["il"])}:ℕ):ℝ)*128*5*4*Real.exp (-{e})) +
    (({I["F"]})/({I["D"]})+({O["F"]})/({O["D"]})) ≤ fee
  norm_num [fee] at hv ht ⊢
  linarith only [hv,ht]
"""
    unit("Budget", src + footer("Chart", "modest"))


def find_guess(s, q, k, width):
    from math import comb

    start = (k + 1 - width) // 2
    ww = [t * comb(10240 - k, q + x - start) for x, t in s]
    ans = []
    for i in range(start, start + width):
        total = sum(ww)
        t = 0
        for (x, _), u in zip(s, ww):
            t += u
            if t * 2 >= total:
                break
        ans.append(x)
        ww = [
            u * (q + x - i) // (10240 - k - q - x + i + 1) for (x, _), u in zip(s, ww)
        ]
    return start, [ans[0]] * start + ans


def witness(v):
    m, k, q, t, a, c, mean, u, J, L, fee, eps, scale, A, B, C = stats(v)
    w = v["width"]
    s = v["prior"]
    start, actions = find_guess(s, q, k, w)
    rows = ",\n   ".join(f"⟨{x},{t}⟩" for x, t in s)
    src = (
        common("Chart", ["DeepFloorReject"])
        + f"""
open Extra.Multi

def prior : Book :=
  [{rows}]

def guess (i : ℕ) : ℕ :=
  {decision(actions)}

theorem within : ∀ b ∈ prior, b.x ≤ 2*{m} ∧ {q}+b.x+{k} ≤ 10240 := by
  simp [prior]

theorem comparison : Multi.verify 10240 {q} {k} {start} {w} {m}
    {A} {B} {C} prior guess = true := by
  decide +kernel

theorem test {{D : Plan}}
    (hr : Supply D ({fee}))
    (hx : intercept D = {a}) (hy : rise D = {c})
    (hz : ∀ x ≤ 2*{m}, |drift 128 80 ({q}+x)| ≤ D.z) :
    ¬ RandomCan (unitGrid (2*512) (2*512)) (slab (2*512) (2*512) 512) {k} ({eps}) := by
  apply reject (n:={t}) (v:={mean}) (u:={u}) (J:={J}) (L:={L})
    (scale:={scale}) hr hx hy _ _ hz _ _ _ _ _ _ _ _ _ _ within _ _ _ _ _ comparison
  all_goals norm_num [averageWeight]
"""
    )
    unit("Trial", src + footer("Chart", "comparison", "test"))


def theorem():
    v = layout()
    m, k, q, t, a, c, mean, u, J, L, fee, eps, scale, A, B, C = stats(v)
    src = common(
        "Chart",
        [
            "DeepFloorBudget",
            "DeepFloorTrial",
            "DeepFloorInletGuide",
            "DeepFloorOceanGuide",
            "UpperRate",
        ],
    )
    src += f"""
open Band

theorem funded : Supply record.plan fee := by
  have bank : ∀ j, Survey (family j).H (record.plan.guide j) record.plan.n {v["e"]} := by
    intro j
    cases j
    · exact Ocean.survey
    exact Inlet.survey
  exact supply family bank budget valid modest

theorem risk_1024 :
    ¬ RandomCan (square 512) (region 512) {k} ({eps}) :=
  test funded lower_term slope_term range_bound

theorem lower_1024 : {k + 1} ≤ K 512 := by
  apply Nat.succ_le_of_lt
  apply lt_of_not_ge
  intro h
  exact risk_1024 ((threshold.mpr h).mono le_rfl (by norm_num))
"""
    unit("Result", src + footer("Chart", "funded", "risk_1024", "lower_1024"))


def render(name="tide"):
    global archive, z
    archive = json.loads((HERE / (name + ".json")).read_text())
    z = Fraction(archive["z"], archive["S"])
    generated.clear()
    for name, g in load().items():
        matrix(name, g)
        for g0 in g["G"]:
            active(name, g, g0)
        table(name, g)
        guides(name, g)
    data()
    support()
    witness(layout())
    theorem()
    return generated


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--export", type=Path)
    parser.add_argument("--name", default="tide")
    opts = parser.parse_args()
    target = opts.export or (ROOT / "formal")
    if opts.export:
        target.mkdir(parents=True, exist_ok=False)
    for name, source in render(opts.name).items():
        path = target / name
        if opts.export:
            path.write_text(source)
        else:
            assert path.read_text() == source, name + " is out of date"
    print(len(generated), "modules", "written" if opts.export else "match")


if __name__ == "__main__":
    main()
