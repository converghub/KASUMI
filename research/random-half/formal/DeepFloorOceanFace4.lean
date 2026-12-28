import DeepFloorOcean

-- Reproduced by scratch/deep-floor/emit_tide.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Ocean
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

private def arc4B (j : ℕ) :=
  if j=0 then 1394034963104 else if j=1 then 827155464124 else if j=2 then 716071158494 else
  if j=3 then 878575082194 else 1059164009990

private theorem arc4Check (j : ℕ) (hj : j ≤ 4) :
    totalCost 128 80 (2*671088640*(4+1)) 100000000000 13339978 1000000 (Seal.side 128 80 4 1 a b) j = arc4B j := by
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def arc4 : Receipt 128 80 (2*671088640*(4+1)) (Seal.side 128 80 4 1 a b) (19789606/10000000) (6222443/500000) where
  S := 100000000000
  U := 13339978
  D := 1000000
  B := arc4B
  countB := arc4Check
  scale := by decide
  denom := by decide
  numer := by decide
  size := by decide
  tilt := by
    intro j hj
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
      norm_num [arc4B,Phase.gap]

theorem focus4 :
    Slow.amount 128 80 (2*671088640*(4+1)) 100000000000 13339978 1000000 (Seal.side 128 80 4 1 a b) = 1117279834442 := by
  decide +kernel

theorem line4 : Gale.Line kernel (5163/5120) (4457687/2000000) (2621413/1000000) (1/10) 4 1 (119506123/500000000000000) := by
  have hκ := show Real.exp (-(1385161/500000)) ≤ (626418308248069/10000000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
  have hq := show Real.exp (-(6222443/500000)) ≤ (39378100131/10000000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
  refine Gale.line (a:=a) (b:=b) (Q:=671088640) (t:=(13339978/1000000)) (κ:=626418308248069/10000000000000000)
    rfl rfl reflected (by decide) (by decide) arc4 rfl
    (by norm_num [billRate]) ?_ ?_
  · exact Seal.focus (by decide) (by decide) (by decide) focus4
      (by norm_num) (by norm_num) hκ
  apply Gale.quote_exp (by norm_num) (by norm_num) hq (w:=591579874453223/5000000000000000)
  · convert show Real.exp (-(6669989/3125000)) ≤ (591579874453223/5000000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial]) using 1
    norm_num
  norm_num [Cup.factor]

end Kasumi.Grid.Deep.Tide.Ocean
#print axioms Kasumi.Grid.Deep.Tide.Ocean.line4
