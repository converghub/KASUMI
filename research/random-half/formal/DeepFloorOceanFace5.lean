import DeepFloorOcean

-- Reproduced by scratch/deep-floor/emit_tide.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Ocean
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

private def arc5B (j : ℕ) :=
  if j=0 then 1200558060150 else if j=1 then 732445788558 else if j=2 then 619050421986 else
  if j=3 then 743107762898 else 910844725200

private theorem arc5Check (j : ℕ) (hj : j ≤ 4) :
    totalCost 128 80 (2*671088640*(5+0)) 100000000000 10015132 1000000 (Seal.side 128 80 5 0 a b) j = arc5B j := by
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def arc5 : Receipt 128 80 (2*671088640*(5+0)) (Seal.side 128 80 5 0 a b) (23286924/10000000) (11304463/1000000) where
  S := 100000000000
  U := 10015132
  D := 1000000
  B := arc5B
  countB := arc5Check
  scale := by decide
  denom := by decide
  numer := by decide
  size := by decide
  tilt := by
    intro j hj
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
      norm_num [arc5B,Phase.gap]

theorem focus5 :
    Slow.amount 128 80 (2*671088640*(5+0)) 100000000000 10015132 1000000 (Seal.side 128 80 5 0 a b) = 953642087368 := by
  decide +kernel

theorem line5 : Gale.Line kernel (5163/5120) (4457687/2000000) (2621413/1000000) (1/10) 5 0 (521852777/1000000000000000) := by
  have hκ := show Real.exp (-(2471631/1000000)) ≤ (26389691731271/312500000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
  have hq := show Real.exp (-(11304463/1000000)) ≤ (30794569573/2500000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
  refine Gale.line (a:=a) (b:=b) (Q:=671088640) (t:=(10015132/1000000)) (κ:=26389691731271/312500000000000)
    rfl rfl reflected (by decide) (by decide) arc5 rfl
    (by norm_num [billRate]) ?_ ?_
  · exact Seal.focus (by decide) (by decide) (by decide) focus5
      (by norm_num) (by norm_num) hκ
  apply Gale.quote_exp (by norm_num) (by norm_num) hq (w:=1349263236851609/10000000000000000)
  · convert show Real.exp (-(2503783/1250000)) ≤ (1349263236851609/10000000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial]) using 1
    norm_num
  norm_num [Cup.factor]

end Kasumi.Grid.Deep.Tide.Ocean
#print axioms Kasumi.Grid.Deep.Tide.Ocean.line5
