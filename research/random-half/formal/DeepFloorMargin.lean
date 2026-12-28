import DeepFloorSurface

noncomputable section
namespace Kasumi.Grid.Deep.Tide
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window Band
variable {D : Plan} {Q : Bool → ℝ} {d e : ℝ}
variable (K : Fleet D d) (A : Finset Place) (J : Adjusted K A Q)
variable (v : D.Valid Q) (S : ∀ j, Survey (K j).H (D.guide j) D.n e)
  (hb : ∀ j, (K j).H.invoice A < 1)
  (hs : ∀ j, Markers.cost (S j) A < 1)
  (hz : |drift 128 80 A.card| ≤ D.z)


include v hb hs in
theorem noiseH (y x : ℕ) (hx : x ≤ 512) :
    |(∑ j, currentH K A J j y x) + liftY y * ratio D A * D.lean Q x| ≤
      liftY y * (D.H x + D.lean Q x) + Rim.slope y * D.U x := by
  simp only [Plan.lean,Plan.H,Plan.U,mul_sum,← sum_add_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => along K A J v S hb hs j y x hx)

include v hz hb hs in
theorem capH {y x : ℕ} (hy : y < 1024) (hx : x ≤ 512) :
    |smoothH K A J y x| ≤ 1 := by
  let b := liftY y
  let s := D.lean Q x
  let f := ratio D A * ((1-b)*D.wall x+b*(D.F x-s))
  have hb0 := ypos y
  have hb1 := (band y hy.le).1
  have h0 := (v.scan x hx).wall
  have hu : |f| ≤ (1-b)*D.wall x + b*|D.F x-s| := by
    unfold f
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (ratio_le A v hz)).trans
      ((abs_add_le _ _).trans ?_)
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hb1) h0),abs_mul,abs_of_nonneg hb0]
  have ht := abs_add_le f ((∑ j, currentH K A J j y x) + liftY y * ratio D A * s)
  refine le_trans (Eq.le ?_)
    (ht.trans ((add_le_add hu (noiseH K A J v S hb hs y x hx)).trans ?_))
  · unfold smoothH carryH f b s
    ring_nf
  unfold b s
  linarith only [safe v hy.le hx]

include v hz in
theorem capV {y x : ℕ} (hy : y ≤ 1024) (hx : x < 512) :
    |smoothV K A J y x| ≤ 1 := by
  have hv : |carryV D A y x| ≤ 8*|D.weight x| * (791/16) := by
    rw [carryV,abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 8)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (by norm_num) (ratio_le A v hz)) (abs_nonneg _)) (band y hy).2
      (abs_nonneg _) (by positivity)
  unfold smoothV
  refine (abs_add_le _ _).trans ((add_le_add hv ?_).trans (v.top _ hx))
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => across K A J v j y x hx)

end Kasumi.Grid.Deep.Tide
#print axioms Kasumi.Grid.Deep.Tide.capH
#print axioms Kasumi.Grid.Deep.Tide.capV
