import DeepFloorInlet

-- Reproduced by scratch/deep-floor/emit_tide.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Inlet
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

private def arc3B (j : ℕ) :=
  if j=0 then 1371002639200 else if j=1 then 930022768578 else if j=2 then 828892054596 else
  if j=3 then 941878767496 else 1076909488030

private theorem arc3Check (j : ℕ) (hj : j ≤ 4) :
    totalCost 128 80 (2*671088640*(3+2)) 100000000000 11682069 1000000 (Seal.side 128 80 3 2 a b) j = arc3B j := by
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def arc3 : Receipt 128 80 (2*671088640*(3+2)) (Seal.side 128 80 3 2 a b) (22455975/10000000) (6254687/500000) where
  S := 100000000000
  U := 11682069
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
    Slow.amount 128 80 (2*671088640*(3+2)) 100000000000 11682069 1000000 (Seal.side 128 80 3 2 a b) = 1143709576450 := by
  decide +kernel

theorem line3 : Gale.Line kernel (5163/5120) (470339/400000) (5148817/1000000) (13/5) 3 2 (12129457/50000000000000) := by
  have hκ := show Real.exp (-(1137603/500000)) ≤ (256939336132863/2500000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
  have hq := show Real.exp (-(6254687/500000)) ≤ (4614854291/1250000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
  refine Gale.line (a:=a) (b:=b) (Q:=671088640) (t:=(11682069/1000000)) (κ:=256939336132863/2500000000000000)
    rfl rfl reflected (by decide) (by decide) arc3 rfl
    (by norm_num [billRate]) ?_ ?_
  · exact Seal.focus (by decide) (by decide) (by decide) focus3
      (by norm_num) (by norm_num) hκ
  apply Gale.quote_exp (by norm_num) (by norm_num) hq (w:=1/5000000000000000)
  · convert show Real.exp (-(455600691/12500000)) ≤ (1/5000000000000000) from
      Seal.exp_upper (by norm_num) (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [Seal.partialExp, Finset.sum_range_succ, Nat.factorial]) using 1
    norm_num
  norm_num [Cup.factor]

end Kasumi.Grid.Deep.Tide.Inlet
#print axioms Kasumi.Grid.Deep.Tide.Inlet.line3
