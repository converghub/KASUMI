import quad_dual
import quad_numeric

/-! Positivity of exact moments and directed rational products. -/
noncomputable section

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

namespace Gram
open Window

theorem integrable_bump {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun t => f t * bump R t) := by
  have h : HasCompactSupport (bump R) :=
    HasCompactSupport.intro (isCompact_Icc (a:=-R) (b:=R)) fun x hx =>
      bump_vanish hR (le_of_not_gt fun h => hx (abs_le.mp h.le))
  exact (hf.mul (bump_smooth R).continuous).integrable_of_hasCompactSupport h.mul_left

theorem ex {R : ℝ} (hR : 0 < R) (k : ℝ) :
    Integrable (fun t => Real.exp (k*t) * bump R t) :=
  integrable_bump hR (continuous_const.mul continuous_id).rexp

theorem minimum {R : ℝ} (hR : 0 < R) (k : ℝ) :
    16*R/15 ≤ moment R k := by
  have h := (ex hR k)
  have i := (ex hR (-k))
  have b : Integrable (bump R) := by simpa using ex hR 0
  have h₁ : (∫ t, Real.exp (-k*t)*bump R t) = moment R k := by
    rw [← exp_integral hR,← integral_neg_eq_self (fun t => Real.exp (k*t) * bump R t) volume]
    simp only [bump_even,neg_mul,mul_neg]
  have hi := integral_mono (b.const_mul 2) (h.add i) (by
    intro t
    change 2 * bump R t ≤ Real.exp (k*t)*bump R t + Real.exp (-k*t)*bump R t
    rw [← add_mul,neg_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (k*t), Real.add_one_le_exp (-(k*t))]) (bump_range _ _).1)
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul,bump_integral hR,integral_add h i,exp_integral hR,h₁] at hi
  linarith

theorem gram {R : ℝ} (hR : 0 < R) (k : ℝ) :
    moment R k ^ 2 ≤ (16*R/15)*moment R (2*k) := by
  let W := 16*R/15
  let a := moment R k
  have b : Integrable (bump R) := by simpa using ex hR 0
  have h : 0 ≤ ∫ t, (W^2*(Real.exp (2*k*t)*bump R t) -
      2*W*a*(Real.exp (k*t)*bump R t)) + a^2*bump R t := by
    refine integral_nonneg (fun t => ?_)
    rw [show 2*k*t = k*t + k*t by ring,Real.exp_add]
    convert mul_nonneg (sq_nonneg (W*Real.exp (k*t)-a)) (bump_range R t).1 using 1
    ring
  rw [integral_add (((ex hR (2*k)).const_mul _).sub' ((ex hR k).const_mul _))
      (b.const_mul _),integral_sub ((ex hR (2*k)).const_mul _) ((ex hR k).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,exp_integral hR,exp_integral hR,
    bump_integral hR] at h
  have hp : 0 < W := by unfold W; positivity
  apply le_of_mul_le_mul_left _ hp
  change W*a^2 ≤ W*(W*moment R (2*k))
  change 0 ≤ W^2*moment R (2*k)-2*W*a*a + a^2*W at h
  linarith

theorem psd {R : ℝ} (hR : 0 < R) (k l : ℝ) :
    (moment R k * moment R l)^2 ≤ (16*R/15)^2*(moment R (2*k)*moment R (2*l)) := by
  rw [mul_pow,sq (16*R/15),mul_mul_mul_comm]
  exact mul_le_mul (gram hR k) (gram hR l) (sq_nonneg _)
    ((sq_nonneg _).trans (gram hR k))

end Gram
end Kasumi.Drive.Measurement

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

namespace Gram
open Window Quadrature.Numeric

/-- A lower first moment and an upper second moment. Both use one
additional bit internally. On the axis both evaluations stay exact. -/
def lower (r k l : ℚ) (j : ℕ) :=
  if 0 < r then max ((16*r/15)^2) (productQ r k l (j+1) - unit (j+1))
  else productQ r k l j

def upper (r k l : ℚ) (j : ℕ) :=
  if k = 0 ∧ l = 0 then (16*r/15)^2 else productQ r k l (j+1) + unit (j+1)

def timeMoment (r : ℚ) (j : ℕ) :=
  if 0 < r then max (16*r/15) (integralQ r (-4) j) else integralQ r (-4) j

theorem lower_zero (r : ℚ) (j : ℕ) : lower r 0 0 j = (16*r/15)^2 := by
  simp [lower,product_zero,max_eq_left (sub_le_self ((16*r/15)^2) (unit_pos (j+1)).le)]

theorem upper_zero (r : ℚ) (j : ℕ) : upper r 0 0 j = (16*r/15)^2 := by
  simp [upper]

theorem twice (j : ℕ) : quantum j = 2 * quantum (j+1) := by
  simp only [quantum,pow_succ]
  field_simp

theorem lower_enclosure {r : ℚ} (hr : 0 < r) (k l : ℚ) (j : ℕ) :
    (16*(r:ℝ)/15)^2 ≤ (lower r k l j:ℝ) ∧
    (lower r k l j:ℝ) ≤ moment r k * moment r l ∧
    moment r k * moment r l - (lower r k l j:ℝ) ≤ quantum j := by
  have h := abs_sub_le_iff.mp (product_spec r k l (j+1))
  have p : (0:ℝ) < r := by exact_mod_cast hr
  have h₀ := minimum p k
  have h₁ := minimum p l
  rw [lower,if_pos hr,Rat.cast_max,Rat.cast_sub,unit_cast,twice j]
  push_cast
  refine ⟨le_max_left _ _,max_le ?_ ?_,?_⟩
  · rw [sq]
    exact mul_le_mul h₀ h₁ (by positivity) (moment_nonnegative p _)
  · linarith [h.2]
  · exact (sub_le_sub_left (le_max_right _ _) _).trans (by linarith [h.1])

theorem lower_spec (r k l : ℚ) (j : ℕ) :
    |moment r k * moment r l - (lower r k l j:ℝ)| ≤ quantum j := by
  by_cases h : 0 < r
  · have f := (lower_enclosure h k l j).2
    rw [abs_of_nonneg (sub_nonneg.mpr f.1)]
    exact f.2
  simpa only [lower,if_neg h] using product_spec r k l j

theorem upper_enclosure (r k l : ℚ) (j : ℕ) :
    moment r k * moment r l ≤ (upper r k l j:ℝ) ∧
    |moment r k * moment r l - (upper r k l j:ℝ)| ≤ quantum j := by
  by_cases h : k = 0 ∧ l = 0
  · rw [h.1,h.2,upper_zero]
    simp [moment_zero,pow_two,quantum]
  have u := abs_sub_le_iff.mp (product_spec r k l (j+1))
  rw [upper,if_neg h,Rat.cast_add,unit_cast,abs_sub_le_iff,twice j]
  have hp : 0 < quantum (j+1) := by unfold quantum; positivity
  exact ⟨by linarith [u.1],by linarith [u.1],by linarith [u.2]⟩

theorem time_spec (r : ℚ) (j : ℕ) :
    |moment r (-4) - (timeMoment r j:ℝ)| ≤ quantum j := by
  have a := integral_spec r (-4) j
  push_cast at a
  by_cases h : 0 < r
  · have hp := minimum (Rat.cast_pos.mpr h) (-4)
    rw [timeMoment,if_pos h,Rat.cast_max]
    push_cast
    have e := (abs_max_sub_max_le_abs (moment r (-4)) (integralQ r (-4) j:ℝ)
      (16*r/15)).trans a
    simpa only [max_eq_left hp,max_comm (integralQ r (-4) j:ℝ)] using e
  simpa only [timeMoment,if_neg h] using a

end Gram
end Kasumi.Drive.Measurement

end

#print axioms Kasumi.Drive.Measurement.Gram.integrable_bump
#print axioms Kasumi.Drive.Measurement.Gram.ex
#print axioms Kasumi.Drive.Measurement.Gram.minimum
#print axioms Kasumi.Drive.Measurement.Gram.gram
#print axioms Kasumi.Drive.Measurement.Gram.psd
#print axioms Kasumi.Drive.Measurement.Gram.lower_zero
#print axioms Kasumi.Drive.Measurement.Gram.upper_zero
#print axioms Kasumi.Drive.Measurement.Gram.twice
#print axioms Kasumi.Drive.Measurement.Gram.lower_enclosure
#print axioms Kasumi.Drive.Measurement.Gram.lower_spec
#print axioms Kasumi.Drive.Measurement.Gram.upper_enclosure
#print axioms Kasumi.Drive.Measurement.Gram.time_spec
