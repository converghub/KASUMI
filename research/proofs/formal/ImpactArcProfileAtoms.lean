import ImpactArcProfileEnclosure

/-! Point arithmetic for a concrete real-endpoint instance. Fixed-grid
projections and all finite recurrences remain active in this instance. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable (x y : ℝ)

theorem atom_neg : bandNeg (exactBand x) = exactBand (-x) := rfl

theorem atom_add : bandPlus exactOutward (exactBand x) (exactBand y) = exactBand (x+y) := rfl

theorem atom_sub : bandSub exactOutward (exactBand x) (exactBand y) = exactBand (x-y) := rfl

theorem atom_mul : bandMul exactOutward (exactBand x) (exactBand y) = exactBand (x*y) := by
  simp [bandMul,exactBand,exactOutward]

theorem atom_div : bandDiv exactOutward (exactBand x) (exactBand y) = exactBand (x/y) := by
  change bandMul exactOutward (exactBand x) (exactBand (1/y)) = _
  rw [atom_mul,mul_one_div]

theorem atom_sq : bandSq exactOutward (exactBand x) = exactBand (x^2) := by
  simp only [bandSq,exactBand,exactOutward,min_self,max_self]
  split
  · rename_i h
    rw [le_antisymm h.1 h.2]
    norm_num
  · rfl

theorem atom_right {z : Band} (hz : z.lo ≤ z.hi) (hy : 0 ≤ y) :
    (bandMul exactOutward z (exactBand y)).lo = z.lo*y := by
  simp only [bandMul,exactBand,exactOutward,min_self]
  exact min_eq_left (mul_le_mul_of_nonneg_right hz hy)

theorem atom_left {z : Band} (hz : z.lo ≤ z.hi) (hx : 0 ≤ x) :
    (bandMul exactOutward (exactBand x) z).lo = x*z.lo := by
  simp only [bandMul,exactBand,exactOutward,min_self]
  exact min_eq_left (mul_le_mul_of_nonneg_left hz hx)

theorem nonnegative_ratio {v w : Band} (hv : v.lo ≤ v.hi) (hw : w.lo ≤ w.hi)
    (hl : 0 ≤ v.lo) (hr : 0 < w.lo) :
    0 ≤ (bandDiv exactOutward v w).lo := by
  have ht := hl.trans hv
  have hh := hr.trans_le hw
  simp only [bandDiv,bandMul,exactOutward,le_min_iff]
  exact ⟨⟨by positivity,by positivity⟩,by positivity,by positivity⟩

theorem fixed_floor (b : ℕ) :
    x-1/4 < (bandGrid (fixed b) (exactBand x)).lo := by
  have hs : (4:ℝ) ≤ fixed b := by
    rw [fixed_exp]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := b)]
  have hh : (0:ℝ) < fixed b := by linarith
  apply (lt_div_iff₀' hh).mpr
  simp only [exactBand]
  linarith only [hs,Int.lt_floor_add_one ((fixed b:ℝ)*x)]

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.atom_neg
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.atom_add
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.atom_sub
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.atom_mul
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.atom_div
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.atom_sq
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.atom_right
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.atom_left
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.nonnegative_ratio
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.fixed_floor
