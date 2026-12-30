import ImpactGridBoxGainBound

/-!
The raw power gap cancels out of the relative error estimate for attenuation. This
holds even for a correction far below a single tick of the chosen dyadic grid.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

theorem neg_quotient_width {a b c g : ℚ} {Y Z : Box}
    (hg : 0 ≤ g) (hb : 0 ≤ Y.lo) (hz : 0 < Z.lo) (hv : Z.lo ≤ Z.hi)
    (he : width Y ≤ a*Y.lo) (hf : width Z ≤ b*Z.lo) (ha : 0 ≤ a)
    (hc : compound a b ≤ c) :
    width (⟨-(g*Y.hi/Z.lo),-(g*Y.lo/Z.hi)⟩ : Box) ≤ c * -(-(g*Y.lo/Z.hi)) := by
  let A : Box := ⟨g*Y.lo,g*Y.hi⟩
  have hA : width A ≤ a*A.lo := by
    simp only [A,width,←mul_sub,mul_left_comm a g]
    exact mul_le_mul_of_nonneg_left he hg
  have H := quotient_width (A:=A) (mul_nonneg hg hb) hz hv ha hA hf
  have he' : 0 ≤ (quotient A Z).lo :=
    div_nonneg (mul_nonneg hg hb) (hz.le.trans hv)
  rw [neg_neg]
  change width (neg (quotient A Z)) ≤ c * (quotient A Z).lo
  rw [width_neg]
  exact H.trans (mul_le_mul_of_nonneg_right hc he')

variable (r : Operating p T d)
include r

theorem secant_relative : width (secant p T d) ≤ 2/10^97 * (secant p T d).lo := by
  let n := (2*d.n:ℚ)
  have hn : 0 ≤ n := by unfold n; positivity
  have h₁ : n*(n-1)*(4/scale p) ≤ n*(2/10^186) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (sub_le_self n zero_le_one) (by positivity)).trans
        (iteration_cost r)) hn
  have h₂ : 2/10^186 ≤ 2/10^97 * (expAt p (-2*T)).lo :=
    le_trans (by decide +kernel : (2:ℚ)/10^186 ≤ 2/10^97*(1/10^89))
      (mul_le_mul_of_nonneg_left (lower_exp r) (by norm_num))
  have h₃ := mul_le_mul_of_nonneg_left h₂ hn
  rw [mul_left_comm n] at h₃
  exact (secant_precise p (duration_pos r) d r.sweeps).trans (h₁.trans (h₃.trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))))

theorem damping_relative :
    width (attenuation p T d (duration_pos r)) ≤ 1/10^96 * -(attenuation p T d (duration_pos r)).hi := by
  have h := duration_pos r
  rw [attenuation_formula p h r.upper d r.sweeps]
  exact neg_quotient_width (pow_nonneg (retained_range (step_pos h d)).1.le _)
    (secant_positive p h r.upper d).le (released_pos p h) (ordered (released_holds p h r.upper))
    (secant_relative r) (release_relative r) (by norm_num) (by decide +kernel)

theorem damping_absolute :
    width (attenuation p T d (duration_pos r)) ≤ 1/10^96 := by
  have ht := duration_pos r
  have hm : -(attenuation p T d ht).hi ≤ 1 := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [Rat.cast_neg,Rat.cast_one]
    have hx := (attenuation_holds p ht r.upper d).2
    have hh := cast_pos ht d
    linarith only [hx,(damping_bounds hh d.steps d.j).1,(eps_bounds hh d.j).2.1]
  exact (damping_relative r).trans (mul_le_of_le_one_right (by norm_num) hm)

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.neg_quotient_width
#print axioms Kasumi.Impact.Port.GridBox.secant_relative
#print axioms Kasumi.Impact.Port.GridBox.damping_relative
#print axioms Kasumi.Impact.Port.GridBox.damping_absolute
