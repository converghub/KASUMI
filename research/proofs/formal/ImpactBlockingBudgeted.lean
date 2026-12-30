import ImpactBlockingFibres

/-! Dimension-adapted compression of the ambiguous-pair problem. A noise
model with k coordinates needs at most 4+k readings. One fewer suffices
if relaxing the noise budget strictly increases the optimal error. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Robust
open Quadratic Set
open scoped Pointwise

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

variable {N : Set Quote} {B d : ℝ} {g : Quote → ℝ}
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {L : V →ₗ[ℝ] Quote} {E : Set V}

variable [Finite ι] [Nonempty ι] [FiniteDimensional ℝ V]

theorem corner (ht : 0 ≤ t) (hc : Convex ℝ E)
    (h : d ∉ chords (reportSet (states t τ σ p q A) (L '' E))) :
    ∃ I : Finset (ι ⊕ Unit), I.card ≤ 4 + Module.finrank ℝ V ∧
      ¬ ∃ x, ∀ i ∈ I, x ∈ cells t τ σ p q A L E d i := by
  letI := Fintype.ofFinite ι
  by_contra! hn
  apply h
  apply shared.mpr
  obtain ⟨x,hx⟩ := Convex.helly_theorem' (s := Finset.univ) (F := cells t τ σ p q A L E d)
    (fun i _ => cells_convex ht hc i) (fun I _ hi => by
      rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_prod,Module.finrank_self] at hi
      obtain ⟨x,hx⟩ := hn I (by omega)
      exact ⟨x,mem_iInter₂.mpr hx⟩)
  exact ⟨x,fun i => mem_iInter₂.mp hx i (Finset.mem_univ _)⟩

theorem support (ht : 0 ≤ t) (he : E.Nonempty) (hc : Convex ℝ E)
    (h : d ∉ chords (reportSet (states t τ σ p q A) (L '' E))) :
    ∃ I : Finset ι, I.Nonempty ∧ I.card ≤ 4 + Module.finrank ℝ V ∧
      (d ∈ chords (reportSet (states t τ σ p q A) (L '' univ)) →
        I.card ≤ 3 + Module.finrank ℝ V) ∧
      ∀ (m : ℕ) [NeZero m] (f : Fin m → ι), (∀ i ∈ I, ∃ j, f j = i) →
        d ∉ chords (reportSet (states t τ σ p q (A ∘ f)) (L '' E)) := by
  obtain ⟨s,hs,hb⟩ := corner ht hc h
  have hn : s.toLeft.Nonempty := by
    by_contra hn
    obtain ⟨z,hz⟩ := he
    refine hb ⟨(0,z-z),?_⟩
    rintro (i|b) hi
    · exact (hn ⟨i,Finset.mem_toLeft.mpr hi⟩).elim
    exact Set.sub_mem_sub hz hz
  have hh : s.toLeft.card + s.toRight.card ≤ 4 + Module.finrank ℝ V :=
    Finset.card_toLeft_add_card_toRight.trans_le hs
  refine ⟨s.toLeft,hn,by omega,?_,?_⟩
  · intro h0
    obtain ⟨x,hx⟩ := shared.mp h0
    have hr : s.toRight.Nonempty := by
      by_contra h1
      refine hb ⟨x,?_⟩
      rintro (i|b) hi
      · exact hx (.inl i)
      exact (h1 ⟨b,Finset.mem_toRight.mpr hi⟩).elim
    have hp := Finset.card_pos.mpr hr
    omega
  intro m _ f hf h1
  obtain ⟨x,hx⟩ := shared.mp h1
  refine hb ⟨x,?_⟩
  rintro (i|z) hi
  · obtain ⟨j,rfl⟩ := hf i (Finset.mem_toLeft.mpr hi)
    exact hx (.inl j)
  exact hx (.inr z)

end Kasumi.Impact.Envelope.Blocking.Robust
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.corner
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.support
