import DeepFloorOcean

-- Reproduced by scratch/deep-floor/emit_tide.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Ocean
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

private def arc3B (j : ℕ) :=
  if j=0 then 1460237884046 else if j=1 then 854008211308 else if j=2 then 761711774526 else
  if j=3 then 895352214648 else 1065893741612

private theorem arc3Check (j : ℕ) (hj : j ≤ 4) :
    totalCost 128 80 (2*671088640*(3+2)) 100000000000 15230868 1000000 (Seal.side 128 80 3 2 a b) j = arc3B j := by
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def arc3 : Receipt 128 80 (2*671088640*(3+2)) (Seal.side 128 80 3 2 a b) (18464883/10000000) (13506523/1000000) where
  S := 100000000000
  U := 15230868
  D := 1000000
  B := arc3B
  countB := arc3Check
  scale := by decide
  denom := by decide
  numer := by decide
  size := by decide
  tilt := by
    intro j hj
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
      norm_num [arc3B,Phase.gap]

theorem focus3 :
    Slow.amount 128 80 (2*671088640*(3+2)) 100000000000 15230868 1000000 (Seal.side 128 80 3 2 a b) = 1153245783992 := by
  decide +kernel

theorem line3 : Gale.Line kernel (5163/5120) (4457687/2000000) (2621413/1000000) (1/10) 3 2 (9164191/125000000000000) := by
  have hκ := show Real.exp (-(1536497/500000)) ≤ (3702590221821/80000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
  have hq := show Real.exp (-(13506523/1000000)) ≤ (6810229687/5000000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
  refine Gale.line (a:=a) (b:=b) (Q:=671088640) (t:=(15230868/1000000)) (κ:=3702590221821/80000000000000)
    rfl rfl reflected (by decide) (by decide) arc3 rfl
    (by norm_num [billRate]) ?_ ?_
  · exact Seal.focus (by decide) (by decide) (by decide) focus3
      (by norm_num) (by norm_num) hκ
  apply Gale.quote_exp (by norm_num) (by norm_num) hq (w:=1607822747447677/10000000000000000)
  · convert show Real.exp (-(11423151/6250000)) ≤ (1607822747447677/10000000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial]) using 1
    norm_num
  norm_num [Cup.factor]

end Kasumi.Grid.Deep.Tide.Ocean
#print axioms Kasumi.Grid.Deep.Tide.Ocean.line3
