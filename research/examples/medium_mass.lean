import free_pde
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Obstructions to control by the ordinary material kinetic energy.
These perturbations are smooth test fields, not solutions of the equations. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

def ripple (i : Axis) (x₀ : Vec) (a n : ℝ) (x : Vec) : Vec :=
  fun l => if l = i then a * Real.sin (n * (x 0 - x₀ 0)) else 0

variable {a : ℝ} (i : Axis) (x₀ : Vec) (n : ℝ)

theorem smooth_ripple : ContDiff ℝ ∞ (ripple i x₀ a n) := by
  apply contDiff_pi.mpr
  intro l
  by_cases h : l = i
  · simp only [ripple,if_pos h]
    exact contDiff_const.mul (contDiff_const.mul ((contDiff_apply ℝ ℝ (0 : Axis)).sub contDiff_const)).sin
  · simp only [ripple,if_neg h]
    exact contDiff_const

theorem grad_ripple (x : Vec) (l j : Axis) :
    spatial (ripple i x₀ a n) x l j =
      if l = i ∧ j = 0 then a * Real.cos (n * (x 0 - x₀ 0)) * n else 0 := by
  have hd := (smooth_ripple (a := a) i x₀ n).differentiable (by simp) x
  have hg := fderiv_pi (φ := fun k y => ripple i x₀ a n y k) (differentiableAt_pi.mp hd)
  unfold spatial
  rw [hg,ContinuousLinearMap.pi_apply]
  by_cases hl : l = i
  · have h := ((((hasFDerivAt_apply (𝕜 := ℝ) 0 x).sub_const (x₀ 0)).const_mul n).sin.const_mul a)
    simp only [ripple,if_pos hl,h.fderiv,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.proj_apply,smul_eq_mul]
    by_cases hj : j = 0 <;> simp [hl,hj,Ne.symm,Pi.single_apply,mul_assoc]
  · simp [ripple,hl]

theorem ripple_size (ha : 0 ≤ a) (x : Vec) : ‖ripple i x₀ a n x‖ ≤ a := by
  apply (pi_norm_le_iff_of_nonneg ha).mpr
  intro l
  by_cases h : l = i
  · simp only [ripple,if_pos h,Real.norm_eq_abs,abs_mul,abs_of_nonneg ha]
    exact mul_le_of_le_one_right ha (Real.abs_sin_le_one _)
  · simpa [ripple,h] using ha

theorem ripple_energy (b : Body) (ha : 0 ≤ a) :
    (∫ x, sq (ripple i x₀ a n x) ∂b.mass) ≤ a^2 * b.mass.real univ / 2 := by
  have hc : Continuous (fun x => sq (ripple i x₀ a n x)) := by
    have h := (smooth_ripple (a := a) i x₀ n).continuous
    unfold sq pair
    fun_prop
  have hi := on_compact_integrable b.compact b.mass_inside hc
  calc
    _ ≤ ∫ _ : Vec, a^2/2 ∂b.mass := by
      apply integral_mono hi (integrable_const _)
      intro x
      have hh := (norm_le_pi_norm (ripple i x₀ a n x) i).trans (ripple_size i x₀ n ha x)
      rw [Real.norm_eq_abs] at hh
      have he : pair (ripple i x₀ a n x) (ripple i x₀ a n x) = (ripple i x₀ a n x i)^2 := by
        simp [pair,ripple,ite_mul,mul_ite,pow_two]
      change sq (ripple i x₀ a n x) ≤ a^2 / 2
      rw [sq,he]
      exact div_le_div_of_nonneg_right (sq_le_sq.mpr (hh.trans (le_abs_self _))) (by norm_num)
    _ = _ := by rw [integral_const,smul_eq_mul]; ring

theorem small_inversion (b : Body) (ha : 0 < a) :
    ∃ u : Vec → Vec, ContDiff ℝ ∞ u ∧ (∀ x, ‖u x‖ ≤ a) ∧
    (∫ x, sq (u x) ∂b.mass) ≤ a^2 * b.mass.real univ / 2 ∧ jac (eye + spatial u x₀) = -1 := by
  refine ⟨ripple 0 x₀ a (-2 / a), smooth_ripple .., ripple_size _ _ _ ha.le,
    ripple_energy _ _ _ b ha.le, ?_⟩
  simp [jac, Matrix.det_fin_three, eye, grad_ripple]
  field_simp
  ring

theorem small_shear (b : Body) (ha : 0 < a) (d : ℝ) :
    ∃ u : Vec → Vec, ContDiff ℝ ∞ u ∧ (∀ x, ‖u x‖ ≤ a) ∧
    (∫ x, sq (u x) ∂b.mass) ≤ a^2 * b.mass.real univ / 2 ∧
    spatial u x₀ 1 0 = d ∧ ∀ x, jac (eye + spatial u x) = 1 := by
  refine ⟨ripple 1 x₀ a (d / a), smooth_ripple .., ripple_size _ _ _ ha.le,
    ripple_energy _ _ _ b ha.le, ?_, ?_⟩
  · simp [grad_ripple]
    field_simp
  · intro x
    simp [jac, Matrix.det_fin_three, eye, grad_ripple]

/-- Both tolerances are independent of the prescribed shear gradient. -/
theorem shear_below_energy (b : Body) (ha : 0 < a) {η : ℝ} (hη : 0 < η) (d : ℝ) :
    ∃ u : Vec → Vec, ContDiff ℝ ∞ u ∧ (∀ x, ‖u x‖ ≤ a) ∧
    (∫ x, sq (u x) ∂b.mass) < η ∧
    spatial u x₀ 1 0 = d ∧ ∀ x, jac (eye + spatial u x) = 1 := by
  let M := b.mass.real univ
  have hm : 0 ≤ M := measureReal_nonneg
  have hp : 0 < M + 1 := by linarith
  let t := min a (min 1 (η / (M + 1)))
  have ht : 0 < t := lt_min ha (lt_min one_pos (div_pos hη hp))
  obtain ⟨u, hu, hs, he, hg, hj⟩ := small_shear x₀ b ht d
  refine ⟨u, hu, fun x => (hs x).trans (min_le_left ..), he.trans_lt ?_, hg, hj⟩
  have h₁ : t ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have h₂ : t * (M + 1) ≤ η :=
    (le_div_iff₀ hp).mp ((min_le_right ..).trans (min_le_right ..))
  have h₃ := mul_le_mul_of_nonneg_right (show t^2 ≤ t by nlinarith) hm
  change t^2 * M / 2 < η
  linarith

/-- No pointwise derivative estimate in terms of ordinary mass energy, even on
smooth volume-preserving shears of arbitrarily small amplitude. -/
theorem no_mass_bound (b : Body) (ha : 0 < a) (C : ℝ) :
    ∃ u : Vec → Vec, ContDiff ℝ ∞ u ∧ (∀ x, ‖u x‖ ≤ a) ∧
    (∀ x, jac (eye + spatial u x) = 1) ∧
    C^2 * (2 * ∫ x, sq (u x) ∂b.mass) < (spatial u x₀ 1 0)^2 := by
  let D := C^2 * (a^2 * b.mass.real univ)
  obtain ⟨u, hu, hs, he, hg, hj⟩ := small_shear x₀ b ha (D + 1)
  refine ⟨u, hu, hs, hj, ?_⟩
  rw [hg]
  have hD : 0 ≤ D := mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) measureReal_nonneg)
  calc
    _ ≤ D := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ < (D + 1)^2 := by nlinarith [sq_nonneg D]

/-- Exact mass-norm realization of every such field rules out even a single
fixed Hilbert representer for pointwise shear evaluation. -/
theorem no_mass_representer (b : Body) (ha : 0 < a)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (v : H) :
    ¬ ∀ u : Vec → Vec, ContDiff ℝ ∞ u → (∀ x, ‖u x‖ ≤ a) →
      (∀ x, jac (eye + spatial u x) = 1) →
      ∃ w : H, ‖w‖^2 = 2 * (∫ x, sq (u x) ∂b.mass) ∧ ⟪v, w⟫ = spatial u x₀ 1 0 := by
  intro h
  obtain ⟨u, hu, hs, hj, hlt⟩ := no_mass_bound x₀ b ha ‖v‖
  obtain ⟨w, hw, hv⟩ := h u hu hs hj
  have hle := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v w) 2
  rw [sq_abs, mul_pow, hw, hv] at hle
  exact (not_lt_of_ge hle) hlt

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.smooth_ripple
#print axioms Kasumi.FreeBoundary.Medium.grad_ripple
#print axioms Kasumi.FreeBoundary.Medium.ripple_size
#print axioms Kasumi.FreeBoundary.Medium.ripple_energy
#print axioms Kasumi.FreeBoundary.Medium.small_inversion
#print axioms Kasumi.FreeBoundary.Medium.small_shear
#print axioms Kasumi.FreeBoundary.Medium.shear_below_energy
#print axioms Kasumi.FreeBoundary.Medium.no_mass_bound
#print axioms Kasumi.FreeBoundary.Medium.no_mass_representer
