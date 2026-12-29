import ImpactMeasureJet
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Smooth tests between an arbitrary compact core and an open patch. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Observation
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set (Dual E)} {D S : Set E} {f g : E → ℝ} {p q : E} {t : ℝ}

variable [FiniteDimensional ℝ E]

theorem cutoff (hc : IsCompact S) (ho : IsOpen D) (hs : S ⊆ D) :
    ∃ g : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ tsupport g ⊆ D ∧
      (∀ x, g x ∈ Icc (0 : ℝ) 1) ∧ ∀ x ∈ S, g x = 1 := by
  obtain ⟨r,hr,h⟩ := hc.exists_cthickening_subset_open ho hs
  obtain ⟨u,hu,hdu,hvu⟩ := (Metric.isOpen_thickening (δ := r) (E := S)).exists_smooth_support_eq
  obtain ⟨v,hv,hdv,hvv⟩ := hc.isClosed.isOpen_compl.exists_smooth_support_eq
  have hA (x : E) : 0 ≤ u x := (hvu (mem_range_self x)).1
  have hB (x : E) : 0 ≤ v x := (hvv (mem_range_self x)).1
  have hP (x : E) : 0 < u x + v x := by
    by_cases hx : x ∈ S
    · have h0 : x ∈ Function.support u := by rw [hu]; exact Metric.self_subset_thickening hr S hx
      exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hA x) (Ne.symm h0)) (hB x)
    · have h0 : x ∈ Function.support v := by rw [hv]; exact hx
      exact add_pos_of_nonneg_of_pos (hA x) (lt_of_le_of_ne (hB x) (Ne.symm h0))
  let g := fun x => u x / (u x + v x)
  have ht : tsupport g ⊆ Metric.cthickening r S := by
    apply closure_minimal _ Metric.isClosed_cthickening
    intro x hx
    apply Metric.thickening_subset_cthickening
    rw [← hu]
    change u x ≠ 0
    intro h0
    apply hx
    simp [g,h0]
  refine ⟨g,hdu.div (hdu.add hdv) (fun x => (hP x).ne'),
    hc.cthickening.of_isClosed_subset isClosed_closure ht,ht.trans h,fun x => ?_,?_⟩
  · exact ⟨div_nonneg (hA x) (hP x).le,(div_le_one (hP x)).mpr (le_add_of_nonneg_right (hB x))⟩
  · intro x hx
    have he : v x = 0 := by
      by_contra hn
      exact (show x ∈ Sᶜ from hv ▸ (show x ∈ Function.support v from hn)) hx
    have hp := hP x
    rw [he,add_zero] at hp
    simp [g,he,hp.ne']

end Kasumi.Impact.Envelope.Observation
#print axioms Kasumi.Impact.Envelope.Observation.cutoff
