import medium_rv_many_base

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels
open Set Filter
open scoped Topology NNReal


theorem late_part (t : ℝ) :
    Tendsto (fun s => part s t) atTop (𝓝 0) := by
  let f := fun u : ℝ => t^2*(u-(2*t/3)*u^2)/(u^2+(t*u-1)^2)
  have h : ContinuousAt f 0 := by
    unfold f
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have H := h.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [show f 0 = 0 by norm_num [f]] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  change f s⁻¹ = part s t
  unfold f part
  have hp : 0 < (s⁻¹)^2+(t*s⁻¹-1)^2 := by positivity
  rw [div_eq_div_iff hp.ne' (by positivity)]
  field_simp
  ring

theorem late_blend (l : List ℝ) (t : ℝ) :
    Tendsto (fun s => blend (s :: l) t) atTop (𝓝 (blend l t)) := by
  simpa only [blend_cons, zero_add] using
    (late_part t).add (tendsto_const_nhds (x := blend l t))

theorem blend_lower (l : List ℝ) {t : ℝ}
    (hl : ∀ s ∈ l, 0 < s ∧ 2*s ≤ t) :
    -(l.length:ℝ)*t^2 ≤ blend l t := by
  induction l with
  | nil => simp [blend]
  | cons s l ih =>
    obtain ⟨hs,hd⟩ := hl s (by simp)
    have hp : -t^2 ≤ part s t := by
      rw [part,le_div_iff₀ (by positivity)]
      have hu : -(1+(t-s)^2) ≤ s-2*t/3 := by nlinarith [sq_nonneg (t-s-1)]
      linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg t)]
    have hb := ih fun r hr => hl r (List.mem_cons_of_mem _ hr)
    rw [blend_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [hp,hb]

theorem blend_peak (l : List ℝ) {t : ℝ} (ht : 0 < t)
    (hl : ∀ s ∈ l, 0 < s ∧ 2*s ≤ t) (hn : 3*(l.length:ℝ) < t) :
    0 < blend (t :: l) t := by
  rw [blend_cons,part,sub_self]
  norm_num
  linarith only [blend_lower l hl,mul_lt_mul_of_pos_right hn (show 0 < t^2 by positivity)]

theorem blend_past (l : List ℝ) {t : ℝ} (ht : 0 < t)
    (hl : ∀ s ∈ l, 2*s ≤ t) :
    blend l t ≤ 0 ∧ (l ≠ [] → blend l t < 0) := by
  induction l with
  | nil => simp [blend]
  | cons s l ih =>
    have hd := hl s (by simp)
    have hp : part s t < 0 := div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity) (by linarith)) (by positivity)
    have hb := (ih fun r hr => hl r (List.mem_cons_of_mem _ hr)).1
    rw [blend_cons]
    exact ⟨by linarith, fun _ => by linarith⟩

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.late_part
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.late_blend
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.blend_lower
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.blend_peak
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.blend_past
