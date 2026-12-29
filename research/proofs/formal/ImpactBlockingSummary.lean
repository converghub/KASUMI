import ImpactBlockingBudgeted

/-! The same affine rule and sharp error serve the full data and a short
subtable. For arbitrary convex price errors six sites suffice. A genuinely
binding error budget reduces the count to five. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Robust
open Quadratic Set
open scoped Pointwise

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

variable {N : Set Quote} {B d : ℝ} {g : Quote → ℝ}
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {L : V →ₗ[ℝ] Quote} {E : Set V}

variable [Finite ι] [Nonempty ι] {m : ℕ} [NeZero m]

theorem recovered (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hn : pair τ σ ∉ range (site ∘ A)) (h : Possible t τ σ p q A)
    (he : N.Nonempty) (hc : Convex ℝ N) (f : Fin m → ι)
    (hf : 2*costOf t τ σ p q A N ∉ chords (reportSet (states t τ σ p q (A ∘ f)) N)) :
    let B := costOf t τ σ p q A N
    costOf t τ σ p q (A ∘ f) N = B ∧
    ∃ g : Predictor, Noisy t τ σ p q (A ∘ f) N (predict g) B ∧
      Noisy t τ σ p q A N (predict g) B := by
  have h1 := hidden_sub f hn
  have h2 := restrict_possible f h
  have h3 := (cost_le ht hp hq h1 h2 he hc (cost_pos ht hn h he).le).mpr hf
  obtain ⟨g,hg⟩ := best ht hp hq h1 h2 he hc
  have h4 := noisy_sub f hg
  have he' := le_antisymm h3 ((best_iff ht hp hq hn h he hc).mp ⟨_,h4⟩)
  rw [he'] at hg h4
  exact ⟨he',g,hg,h4⟩

theorem compressed [FiniteDimensional ℝ V] (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hn : pair τ σ ∉ range (site ∘ A)) (h : Possible t τ σ p q A)
    (he : E.Nonempty) (hc : Convex ℝ E)
    (hm : 4 + Module.finrank ℝ V ≤ m ∨
      (3 + Module.finrank ℝ V ≤ m ∧
      costOf t τ σ p q A (L '' E) < costOf t τ σ p q A (L '' univ))) :
    let N := L '' E
    let B := costOf t τ σ p q A N
    ∃ f : Fin m → ι, costOf t τ σ p q (A ∘ f) N = B ∧
      ∃ g : Predictor, Noisy t τ σ p q (A ∘ f) N (predict g) B ∧
        Noisy t τ σ p q A N (predict g) B := by
  have he' := he.image L
  have hc' := hc.linear_image L
  have hb := (cost_pos ht hn h he').le
  have hh := (cost_le ht hp hq hn h he' hc' hb).mp le_rfl
  obtain ⟨I,hi,h1,h2,h3⟩ := support ht.le he hc hh
  have hs : I.card ≤ m := by
    rcases hm with hm|⟨hm,hlt⟩
    · exact h1.trans hm
    apply le_trans _ hm
    apply h2
    exact not_not.mp (mt (cost_le ht hp hq hn h (univ_nonempty.image L)
      (convex_univ.linear_image L) hb).mpr (not_le.mpr hlt))
  obtain ⟨f,hf⟩ := pad hi hs
  exact ⟨f,recovered ht hp hq hn h he' hc' f (h3 m f hf)⟩

theorem planar (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hn : pair τ σ ∉ range (site ∘ A)) (h : Possible t τ σ p q A)
    (he : N.Nonempty) (hc : Convex ℝ N)
    (hm : 6 ≤ m ∨ (5 ≤ m ∧ costOf t τ σ p q A N < costOf t τ σ p q A univ)) :
    let B := costOf t τ σ p q A N
    ∃ f : Fin m → ι, costOf t τ σ p q (A ∘ f) N = B ∧
      ∃ g : Predictor, Noisy t τ σ p q (A ∘ f) N (predict g) B ∧
        Noisy t τ σ p q A N (predict g) B := by
  have he' (S : Set Quote) : (LinearMap.id : Quote →ₗ[ℝ] Quote) '' S = S := by simp
  have hm' : Module.finrank ℝ Quote = 2 := by
    rw [Module.finrank_prod,Module.finrank_self]
  have hh := compressed (m := m) (L := LinearMap.id) ht hp hq hn h he hc
    (by rw [hm',he',he']; exact hm)
  rwa [he'] at hh

end Kasumi.Impact.Envelope.Blocking.Robust
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.recovered
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.compressed
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.planar
