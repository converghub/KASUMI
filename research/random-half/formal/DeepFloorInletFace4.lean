import DeepFloorInlet

-- Reproduced by scratch/deep-floor/emit_tide.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Inlet
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

private def arc4B (j : ℕ) :=
  if j=0 then 1448436901250 else if j=1 then 823810004072 else if j=2 then 705887097430 else
  if j=3 then 853274678470 else 982242288826

private theorem arc4Check (j : ℕ) (hj : j ≤ 4) :
    totalCost 128 80 (2*671088640*(4+1)) 100000000000 16828244 1000000 (Seal.side 128 80 4 1 a b) j = arc4B j := by
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def arc4 : Receipt 128 80 (2*671088640*(4+1)) (Seal.side 128 80 4 1 a b) (16265059/10000000) (1287227/100000) where
  S := 100000000000
  U := 16828244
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
    Slow.amount 128 80 (2*671088640*(4+1)) 100000000000 16828244 1000000 (Seal.side 128 80 4 1 a b) = 1152248921246 := by
  decide +kernel

theorem line4 : Gale.Line kernel (5163/5120) (470339/400000) (5148817/1000000) (13/5) 4 1 (21732893/200000000000000) := by
  have hκ := show Real.exp (-(741211/250000)) ≤ (515685133057461/10000000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
  have hq := show Real.exp (-(1287227/100000)) ≤ (2568291263/1000000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
  refine Gale.line (a:=a) (b:=b) (Q:=671088640) (t:=(16828244/1000000)) (κ:=515685133057461/10000000000000000)
    rfl rfl reflected (by decide) (by decide) arc4 rfl
    (by norm_num [billRate]) ?_ ?_
  · exact Seal.focus (by decide) (by decide) (by decide) focus4
      (by norm_num) (by norm_num) hκ
  apply Gale.quote_exp (by norm_num) (by norm_num) hq (w:=1/10000000000000000)
  · convert show Real.exp (-(54691793/781250)) ≤ (1/10000000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial]) using 1
    norm_num
  norm_num [Cup.factor]

end Kasumi.Grid.Deep.Tide.Inlet
#print axioms Kasumi.Grid.Deep.Tide.Inlet.line4
