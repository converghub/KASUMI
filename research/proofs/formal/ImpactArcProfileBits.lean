import ImpactArcProfileUniform

/-! The requested truncation depths work uniformly for all natural bit counts.
The statements concern the analytic remainder before interval widening. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable (b : ℕ)

theorem mean_bits : tail (b/2) ≤ 1 / ((2:ℝ)^b) := by
  rw [tail,div_le_div_iff₀ (by positivity) (by positivity),one_mul,one_mul]
  calc
    _ ≤ (2:ℝ)^(2*(b/2)+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = 2 * 4^(b/2) := by rw [pow_succ,pow_mul,mul_comm]; norm_num
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hh : 0 ≤ ((b/2:ℕ):ℝ) := by positivity
      linarith

theorem atan_bits : 2 * atanRadius (b/4+2) ≤ 1 / ((2:ℝ)^b) := by
  let n := b/4+2
  have hi : (2:ℝ)^(4+b) ≤ 5^(2*n+1) := by
    calc
      _ ≤ (2:ℝ)^(2*(2*n+1)) := pow_le_pow_right₀ (by norm_num) (by unfold n; omega)
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [pow_add] at hi
  change 2*(8*((1/5:ℝ)^(2*n+1)/(2*n+1:ℝ))) ≤ _
  rw [div_pow,one_pow,div_div,←mul_div_assoc,←mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num at hi ⊢
  nlinarith only [hi,mul_nonneg (show (0:ℝ) ≤ 5^(2*n+1) by positivity)
    (show 0 ≤ (n:ℝ) by positivity)]

theorem mean_relative_bits (hb : 30 ≤ b) :
    tail (b/2) ≤ 1 / ((48:ℝ)*2^b) := by
  rw [tail,div_le_div_iff₀ (by positivity) (by positivity),one_mul,one_mul]
  calc
    _ ≤ 48*(2:ℝ)^(2*(b/2)+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
    _ = 96*4^(b/2) := by rw [pow_succ,pow_mul]; norm_num; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hh : (15:ℝ) ≤ ((b/2:ℕ):ℝ) := by exact_mod_cast (show 15 ≤ b/2 by omega)
      linarith

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.mean_bits
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.atan_bits
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.mean_relative_bits
