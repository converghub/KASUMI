import ImpactEnvelopeHelly

/-! Sparse dual alternatives for arbitrary compact catalogues. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace


variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
variable {a b c : ι → ℝ}

theorem compact_triples (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    (∃ P T : ℝ, 0 < P ∧ 0 < T ∧ ∀ i, 0 < c i + P * a i + T * b i) ↔
    ∀ x : Fin 3 → ι, ∀ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∑ i, w i * a (x i)) ≤ 0 → (∑ i, w i * b (x i)) ≤ 0 →
      0 < ∑ i, w i * c (x i) := by
  let r := fun i (p : Quote) => c i + p.1 * a i + p.2 * b i
  have hv (δ : ℝ) (i : ι) : Convex ℝ {p | δ ≤ r i p} := by
    have hl : IsLinearMap ℝ (fun p : Quote => p.1*a i + p.2*b i) := by
      constructor
      · intro x y
        simp only [Prod.fst_add, Prod.snd_add]
        ring
      · intro d x
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    have he : {p | δ ≤ r i p} =
        {p : Quote | δ - c i ≤ p.1 * a i + p.2 * b i} := by
      ext z
      simp only [mem_setOf_eq, r]
      constructor <;> intro h <;> linarith
    rw [he]
    exact convex_halfSpace_ge hl _
  have H := compact_helly (r := r) (fun _ => by unfold r; fun_prop)
    (fun _ => by unfold r; fun_prop) hv
  constructor
  · rintro ⟨P,T,hp,ht,h⟩ x
    exact (positive_dual (a ∘ x) (b ∘ x) (c ∘ x)).mp
      ⟨P,T,hp,ht,fun j => h (x j)⟩
  · intro h
    have ht : ∀ x : Fin 3 → ι, ∃ p : Quote, 0 < p.1 ∧ 0 < p.2 ∧ ∀ i, 0 < r (x i) p := by
      intro x
      obtain ⟨P,T,hp,ht,he⟩ := (positive_dual (a ∘ x) (b ∘ x) (c ∘ x)).mpr (h x)
      exact ⟨(P,T),hp,ht,he⟩
    obtain ⟨p,hp,hT,he⟩ := H.mpr ht
    exact ⟨p.1,p.2,hp,hT,he⟩

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.compact_triples
