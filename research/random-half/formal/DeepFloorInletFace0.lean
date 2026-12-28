import DeepFloorInlet

-- Reproduced by scratch/deep-floor/emit_tide.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Inlet
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

private def arc0B (j : ℕ) :=
  if j=0 then 1672614366490 else if j=1 then 1099036972720 else if j=2 then 1100229472574 else
  if j=3 then 1254982726226 else 1414127768062

private theorem arc0Check (j : ℕ) (hj : j ≤ 4) :
    totalCost 128 80 (2*671088640*(0+5)) 100000000000 6092141 1000000 (Seal.side 128 80 0 5 a b) j = arc0B j := by
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def arc0 : Receipt 128 80 (2*671088640*(0+5)) (Seal.side 128 80 0 5 a b) (53129629/10000000) (3906083/250000) where
  S := 100000000000
  U := 6092141
  D := 1000000
  B := arc0B
  countB := arc0Check
  scale := by decide
  denom := by decide
  numer := by decide
  size := by decide
  tilt := by
    intro j hj
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
      norm_num [arc0B,Phase.gap]

theorem focus0 :
    Slow.amount 128 80 (2*671088640*(0+5)) 100000000000 6092141 1000000 (Seal.side 128 80 0 5 a b) = 1331135490306 := by
  decide +kernel

theorem line0 : Gale.Line kernel (5163/5120) (470339/400000) (5148817/1000000) (13/5) 0 5 (4650053/250000000000000) := by
  have hκ := show Real.exp (-(3418207/1000000)) ≤ (65542281898199/2000000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
  have hq := show Real.exp (-(3906083/250000)) ≤ (1638473617/10000000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
  refine Gale.line (a:=a) (b:=b) (Q:=671088640) (t:=(6092141/1000000)) (κ:=65542281898199/2000000000000000)
    rfl rfl reflected (by decide) (by decide) arc0 rfl
    (by norm_num [billRate]) ?_ ?_
  · exact Seal.focus (by decide) (by decide) (by decide) focus0
      (by norm_num) (by norm_num) hκ
  apply Gale.quote_exp (by norm_num) (by norm_num) hq (w:=1)
  · convert show Real.exp (-(0)) ≤ (1) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial]) using 1
    norm_num
  norm_num [Cup.factor]

end Kasumi.Grid.Deep.Tide.Inlet
#print axioms Kasumi.Grid.Deep.Tide.Inlet.line0
