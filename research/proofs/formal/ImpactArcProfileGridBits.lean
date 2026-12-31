import ImpactArcProfileGridSide

/-! Uniform integer-grid budget over the solver's supported bit range. A
separate explicit tolerance accounts for interval uncertainty in alpha, beta. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

def fixed (b : ℕ) : ℤ := 2^(b+20)

theorem fixed_pos (b : ℕ) : 0 < fixed b := by unfold fixed; positivity

theorem fixed_exp (b : ℕ) : (fixed b:ℝ) = 2^b*(1048576:ℝ) := by
  unfold fixed
  push_cast
  rw [pow_add]
  norm_num

variable {b : ℕ} (hl : 80 ≤ b) (hu : b ≤ 1024)

include hl in
theorem series_budget : tail (b/2) ≤ 1/(120*2^b:ℝ) := by
  rw [tail,div_le_div_iff₀ (by positivity) (by positivity),one_mul,one_mul]
  calc
    _ ≤ 120*(2:ℝ)^(2*(b/2)+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
    _ = 240*4^(b/2) := by rw [pow_succ,pow_mul]; norm_num; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hh : (40:ℝ) ≤ ((b/2:ℕ):ℝ) := by exact_mod_cast (show 40 ≤ b/2 by omega)
      linarith

include hu in
theorem round_budget : (((b/2:ℕ):ℝ)+2)/(fixed b:ℝ) ≤ 1/(120*2^b:ℝ) := by
  rw [fixed_exp,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh : ((b/2:ℕ):ℝ) ≤ 512 := by exact_mod_cast (show b/2 ≤ 512 by omega)
  nlinarith only [mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ 2^b by positivity),
    show (0:ℝ) ≤ 2^b by positivity]

theorem perturb_budget {χ : ℝ} (hχ : χ ≤ 1/(480*2^b:ℝ)) :
    1+(fixed b:ℝ)*χ ≤ (fixed b:ℝ)/2 := by
  have hs := fixed_exp b
  have hp : (1:ℝ) ≤ 2^b := one_le_pow₀ (by norm_num)
  rw [hs]
  have hx : (2:ℝ)^b*χ ≤ 1/480 := by
    apply (mul_le_mul_of_nonneg_left hχ (by positivity : (0:ℝ) ≤ 2^b)).trans
    exact le_of_eq (by field_simp; ring)
  linarith

include hl hu in
theorem combined_budget {χ : ℝ} (hχ : χ ≤ 1/(480*2^b:ℝ)) :
    tail (b/2) + ((((b/2:ℕ):ℝ)+2)/(fixed b:ℝ) + 2*χ) ≤ 1/(48*2^b:ℝ) := by
  refine (add_le_add (series_budget hl)
    (add_le_add (round_budget hu) (mul_le_mul_of_nonneg_left hχ (by norm_num)))).trans ?_
  exact le_of_eq (by field_simp; ring)

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.fixed_pos
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.fixed_exp
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.series_budget
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.round_budget
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.perturb_budget
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.combined_budget
