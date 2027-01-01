import shear_data
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A compact incident pulse and its first derivative at every point,
including the two ends of the support. -/
noncomputable section
namespace Kasumi.Antiplane
open Set Filter
open scoped Topology

def positiveSquare (x : ℝ) := (max x 0)^2

theorem positiveSquare_rate (x : ℝ) :
    HasDerivAt positiveSquare (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [max_eq_right h.le,mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    simp [positiveSquare,max_eq_right (show y ≤ 0 from le_of_lt hy)]
  · subst x
    have h₁ : HasDerivWithinAt positiveSquare 0 (Iic 0) 0 :=
      (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr_of_mem
        (fun y hy => by simp [positiveSquare,max_eq_right (show y ≤ 0 from hy)]) (le_refl (0:ℝ))
    have h₂ : HasDerivWithinAt positiveSquare 0 (Ici 0) 0 := by
      have hd : HasDerivAt (fun y : ℝ => y^2) 0 0 := by
        simpa using (hasDerivAt_id' (0:ℝ)).pow 2
      exact hd.hasDerivWithinAt.congr_of_mem (fun y hy => by
        simp [positiveSquare,max_eq_left (show 0 ≤ y from hy)]) (le_refl (0:ℝ))
    simpa using h₁.union h₂
  · rw [max_eq_left h.le]
    have hd : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
      simpa using (hasDerivAt_id' x).pow 2
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    simp [positiveSquare,max_eq_left (show 0 ≤ y from le_of_lt hy)]

theorem positiveSquare_smooth : ContDiff ℝ 1 positiveSquare := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (positiveSquare_rate x).differentiableAt,?_⟩
  rw [show deriv positiveSquare = fun x => 2*max x 0 from
    funext fun x => (positiveSquare_rate x).deriv]
  fun_prop

def cellPulse (a b x : ℝ) := 16*positiveSquare ((x-a)*(b-x))

theorem cellPulse_smooth (a b : ℝ) : ContDiff ℝ 1 (cellPulse a b) :=
  contDiff_const.mul (positiveSquare_smooth.comp
    ((contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id)))

theorem cellPulse_zero {a b x : ℝ} (hab : a ≤ b) (hx : x ≤ a ∨ b ≤ x) :
    cellPulse a b x = 0 := by
  have h : (x-a)*(b-x) ≤ 0 := by
    rcases hx with h|h
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr (h.trans hab))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hab.trans h)) (sub_nonpos.mpr h)
  simp [cellPulse,positiveSquare,max_eq_right h]

theorem pulse_formula : unitPulse = cellPulse 0 1 := by
  ext x
  rw [unitPulse]
  split
  · next h =>
    have hp := mul_nonneg h.1 (sub_nonneg.mpr h.2)
    simp [cellPulse,positiveSquare,max_eq_left hp,mul_pow,mul_assoc]
  · next h =>
    have hn : x < 0 ∨ 1 < x := by
      by_cases hn : x < 0
      · exact Or.inl hn
      exact Or.inr (lt_of_not_ge fun hu => h ⟨not_lt.mp hn,hu⟩)
    exact (cellPulse_zero zero_le_one (hn.imp le_of_lt le_of_lt)).symm

theorem pulse_smooth : ContDiff ℝ 1 unitPulse := pulse_formula.symm ▸ cellPulse_smooth 0 1

theorem pulse_support : Localized unitPulse := by
  intro r hr
  rw [pulse_formula,cellPulse_zero zero_le_one hr]

theorem pulse_bounds (r : ℝ) : unitPulse r ∈ Icc (0:ℝ) 1 := by
  rw [pulse_formula,cellPulse,positiveSquare]
  have h : max ((r-0)*(1-r)) 0 ≤ (1:ℝ)/4 :=
    max_le (by nlinarith only [sq_nonneg (r-1/2)]) (by norm_num)
  exact ⟨by positivity,by linarith only [pow_le_pow_left₀ (le_max_right _ _) h 2]⟩

theorem pulse_mid : unitPulse 0.5 = 1 := by norm_num [unitPulse]

def pulseGradient (q : ℝ) := 32*q*(1-q)*(1-2*q)

theorem pulse_derivative {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    HasDerivAt unitPulse (pulseGradient q) q := by
  rw [pulse_formula]
  have hd := ((hasDerivAt_id' q).sub_const 0).mul ((hasDerivAt_id' q).const_sub 1)
  apply (((positiveSquare_rate _).comp q hd).const_mul 16).congr_deriv
  have hp := mul_nonneg hq.1 (sub_nonneg.mpr hq.2)
  dsimp [pulseGradient]
  rw [sub_zero,max_eq_left hp]
  ring

theorem pulse_slope : HasDerivAt unitPulse 3 0.25 := by
  exact (pulse_derivative (q := 0.25) (by norm_num)).congr_deriv (by norm_num [pulseGradient])

end Kasumi.Antiplane
end
#print axioms Kasumi.Antiplane.positiveSquare_rate
#print axioms Kasumi.Antiplane.positiveSquare_smooth
#print axioms Kasumi.Antiplane.cellPulse_smooth
#print axioms Kasumi.Antiplane.cellPulse_zero
#print axioms Kasumi.Antiplane.pulse_formula
#print axioms Kasumi.Antiplane.pulse_smooth
#print axioms Kasumi.Antiplane.pulse_support
#print axioms Kasumi.Antiplane.pulse_bounds
#print axioms Kasumi.Antiplane.pulse_mid
#print axioms Kasumi.Antiplane.pulse_derivative
#print axioms Kasumi.Antiplane.pulse_slope
