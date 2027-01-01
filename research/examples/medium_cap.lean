import medium_port
import sweep_cap

/-! The prescribed incident profile gives a work bound before the
velocity of any receiver or its local compression history is known. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled Material.Sweep MeasureTheory Set
open scoped RealInnerProductSpace

namespace Port
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : Port H)

def cap := ∫ x, allowance (b.wind x) ∂b.μ

theorem input_le (v : H) : b.input v ≤ b.cap := by
  have hw := b.regular.continuous
  have hv : Continuous (fun x => ⟪b.probe x,v⟫) := b.smooth.continuous.inner continuous_const
  have hp := Reaction.push_continuous
  refine integral_mono (b.integrable ?_) (b.integrable ?_) (fun _ => supply_bound _ _)
  · unfold supply
    fun_prop
  · unfold allowance
    fun_prop

theorem cap_nonneg : 0 ≤ b.cap := by
  apply integral_nonneg
  intro x
  unfold allowance
  exact add_nonneg (mul_nonneg (Reaction.push_nonneg _) (abs_nonneg _)) (by positivity)

end Port

theorem cap_path {E : ℝ → ℝ} {T C : ℝ} (hT : 0 ≤ T)
    (h : ∀ t ∈ Icc 0 T, ∃ w, HasDerivAt E w t ∧ w ≤ C) :
    E T ≤ E 0 + T*C := by
  let f := fun t => E t - t*C
  have aux (t : ℝ) (ht : t ∈ Icc 0 T) : ∃ w, HasDerivAt f w t ∧ w ≤ 0 := by
    obtain ⟨w,hd,hw⟩ := h t ht
    exact ⟨_,hd.sub ((hasDerivAt_id' t).mul_const C),by simpa using sub_nonpos.mpr hw⟩
  have ha : AntitoneOn f (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
    · obtain ⟨_,hd,_⟩ := aux t ht
      exact hd.continuousAt.continuousWithinAt
    · obtain ⟨_,hd,_⟩ := aux t (interior_subset ht)
      exact hd.differentiableAt.differentiableWithinAt
    · obtain ⟨_,hd,hw⟩ := aux t (interior_subset ht)
      exact hd.deriv.le.trans hw
  have hle := ha (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  exact sub_le_iff_le_add.mp (by simpa [f] using hle)

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.Port.input_le
#print axioms Kasumi.FreeBoundary.Medium.Port.cap_nonneg
#print axioms Kasumi.FreeBoundary.Medium.cap_path
