import medium_gc_certificate

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Tail
open Coupled hiding elastic
open Material Set Filter MeasureTheory
open Global
open scoped RealInnerProductSpace NNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {ι : Type*} {e : ι → H} {s : Finset ι}

def Blind (e : ι → H) (s : Finset ι) (w : H) : Prop := ∀ i ∈ s, ⟪e i,w⟫ = 0

def omission (e : ι → H) (s : Finset ι) (a : H) :=
  a - ∑ i ∈ s, ⟪a,e i⟫ • e i

def missing (e : ι → H) (s : Finset ι) (a : H) :=
  Real.sqrt (‖a‖^2 - ∑ i ∈ s, ⟪a,e i⟫^2)

theorem blind_omission (he : Orthonormal ℝ e) (s : Finset ι) (a : H) :
    Blind e s (omission e s a) := by
  intro i hi
  rw [omission,inner_sub_right,he.inner_right_sum _ hi,real_inner_comm,sub_self]

theorem blind_pair {w : H} (hw : Blind e s w) (a : H) :
    ⟪omission e s a,w⟫ = ⟪a,w⟫ := by
  rw [omission,inner_sub_left,sum_inner,sub_eq_self]
  exact Finset.sum_eq_zero fun i hi => by rw [real_inner_smul_left,hw i hi,mul_zero]

theorem blind_norm (he : Orthonormal ℝ e) (s : Finset ι) (a : H) :
    missing e s a = ‖omission e s a‖ := by
  rw [missing,omission,projected_norm he s a,add_sub_cancel_left,Real.sqrt_sq (norm_nonneg _)]

theorem blind_bound (he : Orthonormal ℝ e) {w : H} (hw : Blind e s w) (a : H) :
    |⟪a,w⟫| ≤ missing e s a * ‖w‖ := by
  rw [blind_norm he,← blind_pair hw a]
  exact abs_real_inner_le_norm _ _

theorem omission_le (he : Orthonormal ℝ e) {a : H} {τ : ℝ} (ht : 0 ≤ τ)
    (h : ∀ w, Blind e s w → |⟪a,w⟫| ≤ τ * ‖w‖) : ‖omission e s a‖ ≤ τ := by
  have hw := blind_omission he s a
  have hi := h _ hw
  rw [← blind_pair hw a,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),pow_two] at hi
  rcases (norm_nonneg (omission e s a)).eq_or_lt with h0|hp
  · exact h0.symm.le.trans ht
  · exact le_of_mul_le_mul_right hi hp

/-- The square root of the finite Gram deficit is the best possible
uniform bound over all invisible unit directions. -/
theorem sharp_missing (he : Orthonormal ℝ e) {a : H} {τ : ℝ} (ht : 0 ≤ τ) :
    missing e s a ≤ τ ↔ ∀ w, Blind e s w → |⟪a,w⟫| ≤ τ * ‖w‖ := by
  refine ⟨fun h w hw => (blind_bound he hw a).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _)),fun h => ?_⟩
  rw [blind_norm he]
  exact omission_le he ht h

end Kasumi.FreeBoundary.Medium.Tail
end
#print axioms Kasumi.FreeBoundary.Medium.Tail.blind_omission
#print axioms Kasumi.FreeBoundary.Medium.Tail.blind_pair
#print axioms Kasumi.FreeBoundary.Medium.Tail.blind_norm
#print axioms Kasumi.FreeBoundary.Medium.Tail.blind_bound
#print axioms Kasumi.FreeBoundary.Medium.Tail.omission_le
#print axioms Kasumi.FreeBoundary.Medium.Tail.sharp_missing
