import material_mass
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace Kasumi.FreeBoundary.Material
open Coupled hiding elastic
open Set Filter
open scoped Topology

open Real

/-- Work may dissipate energy. Regularization is removed at zero error
without assuming differentiability of its square root there. -/
theorem growth {T : ℝ} (ht : 0 ≤ T) {D g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ t ∈ Icc 0 T, 0 ≤ D t ∧ 0 ≤ g t ∧
      ∃ w P, HasDerivAt D w t ∧ w ≤ P ∧ P^2 ≤ 2*D t*(g t)^2) :
    √(2*D T) ≤ √(2*D 0) + ∫ t in (0:ℝ)..T, g t := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let f := fun t => √(2*D t + ε^2) - ∫ u in (0:ℝ)..t, g u
  have aux (t : ℝ) (hs : t ∈ Icc 0 T) : ∃ d, HasDerivAt f d t ∧ d ≤ 0 := by
    obtain ⟨he,hn,w,P,hd,hw,hp⟩ := h t hs
    have hy : 0 < 2*D t + ε^2 := by positivity
    have hi := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    refine ⟨_,((((hd.const_mul 2).add_const (ε^2)).sqrt hy.ne').sub hi),?_⟩
    change (2*w)/(2*√(2*D t + ε^2)) - g t ≤ 0
    rw [sub_nonpos,div_le_iff₀ (by positivity : 0 < 2*√(2*D t + ε^2))]
    have hu : P ≤ g t * √(2*D t + ε^2) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt hy.le]
      nlinarith only [hp,mul_nonneg (sq_nonneg ε) (sq_nonneg (g t))]
    linarith
  have ha : AntitoneOn f (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
    · obtain ⟨_,hv,_⟩ := aux s hs
      exact hv.continuousAt.continuousWithinAt
    · obtain ⟨_,hv,_⟩ := aux s (interior_subset hs)
      exact hv.differentiableAt.differentiableWithinAt
    · obtain ⟨_,hv,he⟩ := aux s (interior_subset hs)
      exact hv.deriv.le.trans he
  have hb := ha (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp only [f,intervalIntegral.integral_same,sub_zero] at hb
  have hc : √(2*D 0 + ε^2) ≤ √(2*D 0) + ε := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [add_sq,Real.sq_sqrt (mul_nonneg (by norm_num) (h 0 (left_mem_Icc.mpr ht)).1)]
    linarith only [show 0 ≤ 2*√(2*D 0)*ε by positivity]
  have hl := Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := 2*D T) (sq_nonneg ε))
  linarith only [hb,hc,hl]

end Kasumi.FreeBoundary.Material
end
#print axioms Kasumi.FreeBoundary.Material.growth
