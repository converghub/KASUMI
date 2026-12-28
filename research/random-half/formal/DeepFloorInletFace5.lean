import DeepFloorInlet

-- Reproduced by scratch/deep-floor/emit_tide.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Inlet
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

private def arc5B (j : ℕ) :=
  if j=0 then 1029173795052 else if j=1 then 370869085252 else if j=2 then 222133626422 else
  if j=3 then 322836911176 else 449189861390

private theorem arc5Check (j : ℕ) (hj : j ≤ 4) :
    totalCost 128 80 (2*671088640*(5+0)) 100000000000 16194429 1000000 (Seal.side 128 80 5 0 a b) j = arc5B j := by
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def arc5 : Receipt 128 80 (2*671088640*(5+0)) (Seal.side 128 80 5 0 a b) (12375971/10000000) (4870019/500000) where
  S := 100000000000
  U := 16194429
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
    Slow.amount 128 80 (2*671088640*(5+0)) 100000000000 16194429 1000000 (Seal.side 128 80 5 0 a b) = 707314127644 := by
  decide +kernel

theorem line5 : Gale.Line kernel (5163/5120) (470339/400000) (5148817/1000000) (13/5) 5 0 (158906201/125000000000000) := by
  have hκ := show Real.exp (-(1610909/500000)) ≤ (199412429764841/5000000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
  have hq := show Real.exp (-(4870019/500000)) ≤ (588782984683/10000000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
  refine Gale.line (a:=a) (b:=b) (Q:=671088640) (t:=(16194429/1000000)) (κ:=199412429764841/5000000000000000)
    rfl rfl reflected (by decide) (by decide) arc5 rfl
    (by norm_num [billRate]) ?_ ?_
  · exact Seal.focus (by decide) (by decide) (by decide) focus5
      (by norm_num) (by norm_num) hκ
  apply Gale.quote_exp (by norm_num) (by norm_num) hq (w:=1/10000000000000000)
  · convert show Real.exp (-(210527577/2500000)) ≤ (1/10000000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial]) using 1
    norm_num
  norm_num [Cup.factor]

end Kasumi.Grid.Deep.Tide.Inlet
#print axioms Kasumi.Grid.Deep.Tide.Inlet.line5
