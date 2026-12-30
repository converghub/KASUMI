import ImpactEnvelopeLocal

/-! The supporting plane is strict on each nontrivial segment in the stability domain. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {K : Set (Dual E)} {f g : E → ℝ} {p : E}


theorem strict_support {D : Set E} (hc : Convex ℝ D)
    (h : ∀ x ∈ D, GoodAt K f x) (hp : p ∈ D) {q : E} (hq : q ∈ D) (hne : p ≠ q) :
    tangent f p q < f q := by
  let u := fun t => f (line p (q-p) t)
  have H : ∀ t ∈ Icc (0 : ℝ) 1, GoodAt K f (line p (q-p) t) :=
    fun _ ht => h _ (hc.add_smul_sub_mem hp hq ht)
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ u t := by
    intro t ht
    exact (differentiable (H t ht)).comp t (line_deriv _ _ _).differentiableAt
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv (deriv u) t :=
    fun t ht => (H t ht).positive p (q-p) t rfl (sub_ne_zero.mpr (Ne.symm hne))
  have hm : StrictMonoOn (deriv u) (Icc (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (differentiableAt_of_deriv_ne_zero
        (h2 t ht).ne').continuousAt.continuousWithinAt)
      (fun t ht => h2 t (interior_subset ht))
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope u zero_lt_one
    (fun t ht => (h1 t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h1 t (Ioo_subset_Icc_self ht)).differentiableWithinAt)
  have hd := hm (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self ht) ht.1
  have hz : deriv u 0 = fderiv ℝ f p (q-p) :=
    (variation (differentiable (h p hp)) (q-p)).deriv
  rw [hz, he] at hd
  simp [u, line] at hd
  rw [tangent, map_sub]
  linarith

theorem tangent_congr (he : g =ᶠ[𝓝 p] f) (x : E) :
    tangent g p x = tangent f p x := by
  unfold tangent
  rw [he.eq_of_nhds, he.fderiv_eq]

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.strict_support
#print axioms Kasumi.Impact.Envelope.tangent_congr
