import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-! Scalar endpoint refinement for a validated time panel.
The third derivative is required only on the open interval. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Set

def cubicEnd (x v a j h : ℝ) := x + h*v + h^2/2*a + h^3/6*j

theorem backward_rate {x v a : ℝ → ℝ} {j t : ℝ} (h k : ℝ)
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v (a t) t) (ha : HasDerivAt a j t) :
    HasDerivAt (fun s => cubicEnd (x s) (v s) (a s) k (h-s))
      ((h-t)^2/2*(j-k)) t := by
  have d : HasDerivAt (fun s => h-s) (-1) t := (hasDerivAt_id' t).const_sub h
  refine (((hx.add (d.mul hv)).add (((d.pow 2).div_const 2).mul ha)).add
    (((d.pow 3).div_const 6).mul_const k)).congr_deriv ?_
  norm_num
  ring

/-- The second derivative may be a continuous one-sided extension to
zero. The sign test for the third derivative never evaluates a switch
across the initial endpoint. -/
theorem cubic_panel {x v a j : ℝ → ℝ} {h l u : ℝ} (ht : 0 ≤ h)
    (cx : ContinuousOn x (Icc 0 h)) (cv : ContinuousOn v (Icc 0 h))
    (ca : ContinuousOn a (Icc 0 h))
    (hx : ∀ t ∈ Ioo 0 h, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Ioo 0 h, HasDerivAt v (a t) t)
    (ha : ∀ t ∈ Ioo 0 h, HasDerivAt a (j t) t)
    (hb : ∀ t ∈ Ioo 0 h, j t ∈ Icc l u) :
    x h ∈ Icc (cubicEnd (x 0) (v 0) (a 0) l h) (cubicEnd (x 0) (v 0) (a 0) u h) := by
  let f (k t : ℝ) := cubicEnd (x t) (v t) (a t) k (h-t)
  have hc (k) : ContinuousOn (f k) (Icc 0 h) := by
    unfold f cubicEnd
    fun_prop
  have hd (k) (t) (hs : t ∈ Ioo 0 h) :
      HasDerivAt (f k) ((h-t)^2/2*(j t - k)) t :=
    backward_rate h k (hx t hs) (hv t hs) (ha t hs)
  have hL : MonotoneOn (f l) (Icc 0 h) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 h) (hc l)
    · rw [interior_Icc]
      exact fun s hs => (hd l s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hd l s hs).deriv]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (hb s hs).1)
  have hU : AntitoneOn (f u) (Icc 0 h) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 h) (hc u)
    · rw [interior_Icc]
      exact fun s hs => (hd u s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hd u s hs).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hb s hs).2)
  have he (k) : f k h = x h := by simp [f,cubicEnd]
  have hz (k) : f k 0 = cubicEnd (x 0) (v 0) (a 0) k h := by simp only [f,sub_zero]
  rw [mem_Icc,← hz,← hz]
  exact ⟨(hL (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht).trans_eq (he l),
    (he u).ge.trans (hU (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht)⟩

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.backward_rate
#print axioms Kasumi.FreeBoundary.Medium.cubic_panel
