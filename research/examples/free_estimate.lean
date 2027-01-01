import free_relative

/-! A quadratic transport estimate. The coefficient is bounded on the
actual compact space-time image, without a global Lipschitz condition. -/
noncomputable section
namespace Kasumi.FreeBoundary.Motion
open Coupled hiding elastic
open Set MeasureTheory

variable {m : Motion} {b : Body} {d : Drift} {c T t L : ℝ}

theorem norm_sq_le (r : Vec) : ‖r‖^2 ≤ 2 * sq r := by
  have he : 2 * sq r = ∑ i, r i * r i := by unfold sq pair; ring
  rw [he]
  have ha (i : Axis) : ‖r i‖^2 ≤ ∑ j, r j * r j := by
    rw [Real.norm_eq_abs,sq_abs,pow_two]
    exact Finset.single_le_sum (f := fun j => r j * r j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).mp
    ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
      fun i => Real.le_sqrt_of_sq_le (ha i))

theorem quadratic_le (A : Vec →L[ℝ] Vec) (r : Vec) :
    -pair r (A r) ≤ 6 * ‖A‖ * sq r := by
  have hi (i : Axis) : -(r i * A r i) ≤ ‖A‖ * (2 * sq r) := by
    calc
      _ ≤ |r i * A r i| := neg_le_abs _
      _ = ‖r i‖ * ‖A r i‖ := by rw [abs_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      _ ≤ ‖r‖ * (‖A‖ * ‖r‖) := mul_le_mul (norm_le_pi_norm _ _)
        ((norm_le_pi_norm _ _).trans (A.le_opNorm _)) (norm_nonneg _) (norm_nonneg _)
      _ = ‖A‖ * ‖r‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (norm_sq_le r) (norm_nonneg _)
  rw [pair,Fin.sum_univ_three]
  linarith only [hi 0,hi 1,hi 2]

def tangent (d : Drift) (c t : ℝ) (y : Vec) : Vec →L[ℝ] Vec :=
  (dilation c t ^ 2)⁻¹ • fderiv ℝ d.U y

theorem flux_difference (d : Drift) (c t : ℝ) (y z : Vec) :
    fderiv ℝ (sq ∘ d.U) y z / dilation c t ^ 2 -
      pair z (fderiv ℝ d.U y z) / dilation c t ^ 2 =
      -pair (z - d.U y) (tangent d c t y (z - d.U y)) := by
  rw [fderiv_comp y (sq_c1.differentiable le_rfl _) (d.smooth.differentiable le_rfl _),
    ContinuousLinearMap.comp_apply,sq_rate]
  simp only [tangent,ContinuousLinearMap.smul_apply,map_sub,d.along,sub_zero,pair,
    Fin.sum_univ_three,Pi.sub_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
  ring

namespace Flow

theorem joint_frame (h : m.Flow b d c T)
    (hp : ∀ s ∈ Icc 0 T, 0 < dilation c s) (K : Set Vec) :
    ContinuousOn (fun p : ℝ × Vec => m.Y c p.1 p.2) (Icc 0 T ×ˢ K) := by
  have hc : Continuous (fun p : ℝ × Vec => dilation c p.1) :=
    continuous_const.add (continuous_const.mul continuous_fst)
  exact (hc.continuousOn.inv₀ fun p h => (hp p.1 h.1).ne').smul h.joint.continuousOn

theorem tangent_bound (h : m.Flow b d c T) (hp : ∀ s ∈ Icc 0 T, 0 < dilation c s) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc 0 T, ∀ x ∈ b.region,
      6 * ‖tangent d c s (m.Y c s x)‖ ≤ L := by
  have hc : Continuous (fun p : ℝ × Vec => dilation c p.1 ^ 2) :=
    (continuous_const.add (continuous_const.mul continuous_fst)).pow _
  have hd : ContinuousOn (fun p : ℝ × Vec => tangent d c p.1 (m.Y c p.1 p.2))
      (Icc 0 T ×ˢ b.region) :=
    (hc.continuousOn.inv₀ fun p h => pow_ne_zero _ (hp p.1 h.1).ne').smul
      ((d.smooth.continuous_fderiv le_rfl).comp_continuousOn (h.joint_frame hp b.region))
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod b.compact).exists_bound_of_continuousOn hd
  refine ⟨6 * |B|,by positivity,fun s hs x hx => ?_⟩
  exact mul_le_mul_of_nonneg_left ((hB (s,x) ⟨hs,hx⟩).trans (le_abs_self B)) (by norm_num)

end Flow
end Kasumi.FreeBoundary.Motion
end
#print axioms Kasumi.FreeBoundary.Motion.norm_sq_le
#print axioms Kasumi.FreeBoundary.Motion.quadratic_le
#print axioms Kasumi.FreeBoundary.Motion.flux_difference
#print axioms Kasumi.FreeBoundary.Motion.Flow.joint_frame
#print axioms Kasumi.FreeBoundary.Motion.Flow.tangent_bound
