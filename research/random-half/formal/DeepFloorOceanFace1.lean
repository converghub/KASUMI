import DeepFloorOcean

-- Reproduced by scratch/deep-floor/emit_tide.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Ocean
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

private def arc1B (j : ℕ) :=
  if j=0 then 1362115019918 else if j=1 then 721713782628 else if j=2 then 559416883050 else
  if j=3 then 710844414996 else 880036666426

private theorem arc1Check (j : ℕ) (hj : j ≤ 4) :
    totalCost 128 80 (2*671088640*(1+4)) 100000000000 11743976 1000000 (Seal.side 128 80 1 4 a b) j = arc1B j := by
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def arc1 : Receipt 128 80 (2*671088640*(1+4)) (Seal.side 128 80 1 4 a b) (22246897/10000000) (12491817/1000000) where
  S := 100000000000
  U := 11743976
  D := 1000000
  B := arc1B
  countB := arc1Check
  scale := by decide
  denom := by decide
  numer := by decide
  size := by decide
  tilt := by
    intro j hj
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
      norm_num [arc1B,Phase.gap]

theorem focus1 :
    Slow.amount 128 80 (2*671088640*(1+4)) 100000000000 11743976 1000000 (Seal.side 128 80 1 4 a b) = 1048728705230 := by
  decide +kernel

theorem line1 : Gale.Line kernel (5163/5120) (4457687/2000000) (2621413/1000000) (1/10) 1 4 (365592839/1000000000000000) := by
  have hκ := show Real.exp (-(3137/1000)) ≤ (217064206315973/5000000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
  have hq := show Real.exp (-(12491817/1000000)) ≤ (18786370871/5000000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
  refine Gale.line (a:=a) (b:=b) (Q:=671088640) (t:=(11743976/1000000)) (κ:=217064206315973/5000000000000000)
    rfl rfl reflected (by decide) (by decide) arc1 rfl
    (by norm_num [billRate]) ?_ ?_
  · exact Seal.focus (by decide) (by decide) (by decide) focus1
      (by norm_num) (by norm_num) hκ
  apply Gale.quote_exp (by norm_num) (by norm_num) hq (w:=250061154790031/400000000000000)
  · convert show Real.exp (-(1467997/3125000)) ≤ (250061154790031/400000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial]) using 1
    norm_num
  norm_num [Cup.factor]

end Kasumi.Grid.Deep.Tide.Ocean
#print axioms Kasumi.Grid.Deep.Tide.Ocean.line1
