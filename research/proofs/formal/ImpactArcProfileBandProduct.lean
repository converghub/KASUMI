import ImpactArcProfileBands

/-! Sharp interval products and squares. Crossing zero changes only the squared
lower endpoint. All divisions used below have a positive denominator. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable (o : Outward)

def bandMul (z w : Band) : Band :=
  o.box (min (min (z.lo*w.lo) (z.lo*w.hi)) (min (z.hi*w.lo) (z.hi*w.hi)))
        (max (max (z.lo*w.lo) (z.lo*w.hi)) (max (z.hi*w.lo) (z.hi*w.hi)))

def bandDiv (z w : Band) := bandMul o z ⟨1/w.hi,1/w.lo⟩

def bandSq (z : Band) : Band :=
  o.box (if z.lo ≤ 0 ∧ 0 ≤ z.hi then 0 else min (z.lo^2) (z.hi^2)) (max (z.lo^2) (z.hi^2))

def bandAbsHi (z : Band) := max (-z.lo) z.hi

variable {z w : Band} {x y : ℝ}

theorem between_mul (hz : Holds z x) (a : ℝ) :
    min (a*z.lo) (a*z.hi) ≤ a*x ∧ a*x ≤ max (a*z.lo) (a*z.hi) := by
  rcases le_total 0 a with h|h
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hz.1 h),
      le_max_of_le_right (mul_le_mul_of_nonneg_left hz.2 h)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hz.2 h),
      le_max_of_le_left (mul_le_mul_of_nonpos_left hz.1 h)⟩

theorem mul_band (hz : Holds z x) (hw : Holds w y) :
    Holds (bandMul o z w) (x*y) := by
  have hh := between_mul hz y
  rw [mul_comm y,mul_comm y,mul_comm y] at hh
  apply o.contains
  · exact (min_le_min (between_mul hw z.lo).1 (between_mul hw z.hi).1).trans hh.1
  · exact hh.2.trans (max_le_max (between_mul hw z.lo).2 (between_mul hw z.hi).2)

theorem div_band (hz : Holds z x) (hw : Holds w y) (hp : 0 < w.lo) :
    Holds (bandDiv o z w) (x/y) := by
  have hh : Holds (⟨1/w.hi,1/w.lo⟩ : Band) (1/y) :=
    ⟨div_le_div_of_nonneg_left zero_le_one (hp.trans_le hw.1) hw.2,
      div_le_div_of_nonneg_left zero_le_one hp hw.1⟩
  rw [←mul_one_div]
  exact mul_band o hz hh

theorem abs_band (hz : Holds z x) : |x| ≤ bandAbsHi z := by
  rw [abs_le,bandAbsHi]
  exact ⟨neg_le.mp (le_max_of_le_left (neg_le_neg hz.1)),
    le_max_of_le_right hz.2⟩

theorem square_band (hz : Holds z x) : Holds (bandSq o z) (x^2) := by
  apply o.contains
  · split
    · exact sq_nonneg _
    · rename_i h
      by_cases hl : z.lo ≤ 0
      · have hh := lt_of_not_ge (show ¬0 ≤ z.hi from fun hu => h ⟨hl,hu⟩)
        exact min_le_of_right_le (by nlinarith [hz.2])
      · exact min_le_of_left_le (by nlinarith [hz.1])
  · have hs := pow_le_pow_left₀ (abs_nonneg _) (abs_band hz) 2
    rw [sq_abs,bandAbsHi] at hs
    rcases max_choice (-z.lo) z.hi with he|he
    · rw [he,neg_sq] at hs
      exact le_max_of_le_left hs
    · rw [he] at hs
      exact le_max_of_le_right hs

theorem square_floor (z : Band) : 0 ≤ (bandSq o z).lo := by
  apply o.zeroSign
  split
  · exact le_rfl
  · exact le_min (sq_nonneg _) (sq_nonneg _)

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.between_mul
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.mul_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.div_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.abs_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.square_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.square_floor
