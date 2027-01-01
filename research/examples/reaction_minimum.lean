import EvolveMotion
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Existence and residual bounds for an arbitrary finite set of face
velocities. The action needs only continuity and derivatives along lines.
The residual need not be differentiable at the onset of compression. -/
noncomputable section
namespace Kasumi.Reaction
open Set Filter Metric Finset
open scoped Topology

variable {I : Type} [Fintype I] {a : ℝ} {R : (I → ℝ) → I → ℝ}

theorem action_norm_sq {u z : I → ℝ} (ha : 0 < a)
    (h : a * (∑ i, z i ^ 2) ≤ ∑ i, u i * z i) :
    a ^ 2 * (∑ i, z i ^ 2) ≤ ∑ i, u i ^ 2 := by
  have hn : 0 ≤ ∑ i, z i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rcases hn.eq_or_lt with h0|hp
  · rw [← h0, mul_zero]
    exact sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = (a * ∑ i, z i ^ 2) ^ 2 := by ring
    _ ≤ (∑ i, u i * z i) ^ 2 := pow_le_pow_left₀ (mul_nonneg ha.le hn) h 2
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq univ u z

theorem action_coordinate {u z : I → ℝ} (ha : 0 < a)
    (h : a ^ 2 * (∑ i, z i ^ 2) ≤ ∑ i, u i ^ 2) (i : I) :
    |z i| ≤ (∑ j, |u j|) / a := by
  apply (le_div_iff₀ ha).mpr
  apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) ha.le) (sum_nonneg fun _ _ => abs_nonneg _)).mp
  rw [mul_pow,sq_abs,mul_comm]
  calc
    _ ≤ a ^ 2 * (∑ j, z j ^ 2) := mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun j => z j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)) (sq_nonneg _)
    _ ≤ ∑ j, u j ^ 2 := h
    _ ≤ _ := by
      simpa only [sq_abs] using sum_sq_le_sq_sum_of_nonneg
        (s := univ) (f := fun j => |u j|) (fun _ _ => abs_nonneg _)

theorem root_error_sq (ha : 0 < a)
    (hm : ∀ x y : I → ℝ, a * (∑ i, (x i - y i)^2) ≤ ∑ i, (R x i - R y i) * (x i - y i))
    {x : I → ℝ} (hx : R x = 0) (w : I → ℝ) :
    a ^ 2 * (∑ i, (w i - x i) ^ 2) ≤ ∑ i, (R w i) ^ 2 := by
  apply action_norm_sq (z := w - x) ha
  simpa only [hx,Pi.zero_apply,sub_zero] using hm w x

theorem root_error (ha : 0 < a)
    (hm : ∀ x y : I → ℝ, a * (∑ i, (x i - y i)^2) ≤ ∑ i, (R x i - R y i) * (x i - y i))
    {x : I → ℝ} (hx : R x = 0) (w : I → ℝ) (i : I) :
    |w i - x i| ≤ (∑ j, |R w j|) / a :=
  action_coordinate (z := w - x) ha (root_error_sq ha hm hx w) i

theorem root_unique (ha : 0 < a)
    (hm : ∀ x y : I → ℝ, a * (∑ i, (x i - y i)^2) ≤ ∑ i, (R x i - R y i) * (x i - y i))
    {x y : I → ℝ} (hx : R x = 0) (hy : R y = 0) : x = y := by
  funext i
  have he := root_error ha hm hy x i
  rw [hx] at he
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using he))

theorem inward_action {F : (I → ℝ) → ℝ} {x : I → ℝ} {r : ℝ}
    (hx : x ∈ closedBall 0 r) (hmin : IsMinOn F (closedBall 0 r) x)
    (hd : ∀ y : I → ℝ, HasDerivAt (fun t : ℝ => F (x + t • y)) (∑ i, R x i * y i) 0) :
    ∑ i, R x i * x i ≤ 0 := by
  have hh : 0 ≤ ∑ i, R x i * (-x) i := by
    apply ge_of_tendsto (hd (-x)).tendsto_slope_zero_right
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    simp only [zero_add,zero_smul,add_zero,smul_eq_mul]
    refine mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr (isMinOn_iff.mp hmin _ ?_))
    rw [smul_neg,← sub_eq_add_neg,← one_smul ℝ x,smul_smul,mul_one,← sub_smul,mem_closedBall,
      dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    rw [mem_closedBall,dist_zero_right] at hx
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.1.le)).trans hx
  simpa only [Pi.neg_apply,mul_neg,sum_neg_distrib,neg_nonneg] using hh

/-- Minimize over a closed ball, then use an inward variation to prove
that the minimizer is strictly in its interior. The final variation
uses the residual itself as the direction. -/
theorem root_of_action (R : (I → ℝ) → I → ℝ) (F : (I → ℝ) → ℝ) (hc : Continuous F)
    (hd : ∀ x y : I → ℝ, HasDerivAt (fun t : ℝ => F (x + t • y)) (∑ i, R x i * y i) 0)
    {a : ℝ} (ha : 0 < a)
    (hm : ∀ x y : I → ℝ, a * (∑ i, (x i - y i)^2) ≤ ∑ i, (R x i - R y i) * (x i - y i)) :
    ∃ x, R x = 0 := by
  let b := (∑ i, |R 0 i|) / a
  have hb : 0 ≤ b := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) ha.le
  have hn : (closedBall (0 : I → ℝ) (b + 1)).Nonempty :=
    ⟨0,mem_closedBall_self (by linarith)⟩
  obtain ⟨x,hx,hmin⟩ := (isCompact_closedBall _ _).exists_isMinOn hn hc.continuousOn
  have hin := inward_action (R := R) hx hmin (hd x)
  have he : a * (∑ i, x i ^ 2) ≤ ∑ i, (-R 0) i * x i := by
    have h := hm x 0
    simp only [Pi.zero_apply,sub_zero,sub_mul,sum_sub_distrib] at h
    simp only [Pi.neg_apply,neg_mul,sum_neg_distrib]
    linarith only [hin,h]
  have hnorm : ‖x‖ ≤ b := by
    apply (pi_norm_le_iff_of_nonneg hb).mpr
    intro i
    simpa only [b,Real.norm_eq_abs,Pi.neg_apply,abs_neg] using
      action_coordinate ha (action_norm_sq ha he) i
  have hi : x ∈ ball (0 : I → ℝ) (b + 1) := by
    rw [mem_ball,dist_zero_right]
    linarith
  have hh : IsLocalMin (fun t : ℝ => F (x + t • R x)) 0 := by
    have ht : Tendsto (fun t : ℝ => x + t • R x) (𝓝 0) (𝓝 x) := by
      simpa [ContinuousAt] using (continuous_const.add (continuous_id.smul continuous_const) :
        Continuous (fun t : ℝ => x + t • R x)).continuousAt (x := 0)
    filter_upwards [ht.eventually (closedBall_mem_nhds_of_mem hi)] with t h
    simpa only [zero_smul,add_zero] using isMinOn_iff.mp hmin _ h
  have hz := hh.hasDerivAt_eq_zero (hd x (R x))
  refine ⟨x,funext fun i => ?_⟩
  exact mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (f := fun j => R x j * R x j) (fun _ _ => mul_self_nonneg _)).mp hz i (mem_univ _))

end Kasumi.Reaction
end
#print axioms Kasumi.Reaction.action_norm_sq
#print axioms Kasumi.Reaction.action_coordinate
#print axioms Kasumi.Reaction.root_error_sq
#print axioms Kasumi.Reaction.root_error
#print axioms Kasumi.Reaction.root_unique
#print axioms Kasumi.Reaction.inward_action
#print axioms Kasumi.Reaction.root_of_action
