import DeepFloorOcean

-- Reproduced by scratch/deep-floor/emit_tide.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Ocean
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

private def arc2B (j : ℕ) :=
  if j=0 then 1457031546460 else if j=1 then 799368592496 else if j=2 then 683617062250 else
  if j=3 then 821523059828 else 987631299946

private theorem arc2Check (j : ℕ) (hj : j ≤ 4) :
    totalCost 128 80 (2*671088640*(2+3)) 100000000000 14471050 1000000 (Seal.side 128 80 2 3 a b) j = arc2B j := by
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def arc2 : Receipt 128 80 (2*671088640*(2+3)) (Seal.side 128 80 2 3 a b) (19284496/10000000) (1332169/100000) where
  S := 100000000000
  U := 14471050
  D := 1000000
  B := arc2B
  countB := arc2Check
  scale := by decide
  denom := by decide
  numer := by decide
  size := by decide
  tilt := by
    intro j hj
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
      norm_num [arc2B,Phase.gap]

theorem focus2 :
    Slow.amount 128 80 (2*671088640*(2+3)) 100000000000 14471050 1000000 (Seal.side 128 80 2 3 a b) = 1130879443682 := by
  decide +kernel

theorem line2 : Gale.Line kernel (5163/5120) (4457687/2000000) (2621413/1000000) (1/10) 2 3 (20758591/200000000000000) := by
  have hκ := show Real.exp (-(1632393/500000)) ≤ (95512775256253/2500000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
  have hq := show Real.exp (-(1332169/100000)) ≤ (16385650511/10000000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
  refine Gale.line (a:=a) (b:=b) (Q:=671088640) (t:=(14471050/1000000)) (κ:=95512775256253/2500000000000000)
    rfl rfl reflected (by decide) (by decide) arc2 rfl
    (by norm_num [billRate]) ?_ ?_
  · exact Seal.focus (by decide) (by decide) (by decide) focus2
      (by norm_num) (by norm_num) hκ
  apply Gale.quote_exp (by norm_num) (by norm_num) hq (w:=628426112548657/2000000000000000)
  · convert show Real.exp (-(289421/250000)) ≤ (628426112548657/2000000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial]) using 1
    norm_num
  norm_num [Cup.factor]

end Kasumi.Grid.Deep.Tide.Ocean
#print axioms Kasumi.Grid.Deep.Tide.Ocean.line2
