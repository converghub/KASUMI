import ThermalThreshold

/-! Blind identification for a normalized spectrum with at most `s`
active rates. Zero weights and repeated rates can pad the description.
The upper bound uses no prescribed common catalogue or rate spacing. -/
noncomputable section
namespace Kasumi.Thermal.Free
open Finset PhaseAffine

variable {s r : ℕ} {D E : Set ℝ} {H G : ℝ → ℝ}

/-- A rate list of length at most `s` suffices. The list is not observed. -/
def Sparse (s : ℕ) (D : Set ℝ) (H : ℝ → ℝ) :=
  ∃ L p : Fin s → ℝ, (∀ i, L i ∈ D) ∧ Prob p ∧
    ∀ T, 0 ≤ T → H T = signal L p T

/-- Candidate supports can differ and may have common or repeated entries.
One synthetic catalogue of size at most `s+r` suffices to compare them. -/
theorem sparse_union (h : Sparse s D H) (g : Sparse r E G) :
    ∃ S : Finset ℝ, S.card ≤ s+r ∧ (S : Set ℝ) ⊆ D ∪ E ∧ ∃ p q : S → ℝ, Prob p ∧ Prob q ∧
      ∀ T, 0 ≤ T → H T = signal Subtype.val p T ∧ G T = signal Subtype.val q T := by
  classical
  obtain ⟨L,p,hL,hp,hH⟩ := h
  obtain ⟨K,q,hK,hq,hG⟩ := g
  let S := univ.image L ∪ univ.image K
  have hc : S.card ≤ s+r := (card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans_eq (by simp)) (card_image_le.trans_eq (by simp)))
  have hS : (S : Set ℝ) ⊆ D ∪ E := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact Or.inl (hL i)
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact Or.inr (hK i)
  let e : Fin s → S := fun i => ⟨L i,mem_union_left _ (mem_image_of_mem _ (mem_univ i))⟩
  let f : Fin r → S := fun i => ⟨K i,mem_union_right _ (mem_image_of_mem _ (mem_univ i))⟩
  obtain ⟨u,hu,h₁⟩ := shift_catalogue Subtype.val e hp
  obtain ⟨v,hv,h₂⟩ := shift_catalogue Subtype.val f hq
  exact ⟨S,hc,hS,u,v,hu,hv,fun T hT =>
    ⟨(hH T hT).trans (h₁ T).symm,(hG T hT).trans (h₂ T).symm⟩⟩

/-- `s+r−1` exact positive samples separate any two such curves, without
a prior catalogue. The observation times may be irregular. -/
theorem sparse_unique_or {J : Type*} [Fintype J] {t : J → ℝ}
    (ht : ∀ j, 0 < t j) (hd : Function.Injective t)
    (hn : s+r ≤ Fintype.card J + 1 ∨ (D ∪ E).encard ≤ ↑(Fintype.card J + 1))
    (h : Sparse s D H) (g : Sparse r E G) (he : ∀ j, H (t j) = G (t j)) :
    ∀ T, 0 ≤ T → H T = G T := by
  obtain ⟨S,hS,hs,p,q,hp,hq,h'⟩ := sparse_union h g
  have hi : Function.Injective (Subtype.val : S → ℝ) := Subtype.val_injective
  have hc : Fintype.card S ≤ Fintype.card J + 1 := by
    rw [Fintype.card_coe]
    rcases hn with h | h
    · exact hS.trans h
    have h' := (Set.encard_mono hs).trans h
    rw [Set.encard_coe_eq_coe_finsetCard] at h'
    exact_mod_cast h'
  have hsig (j) : signal Subtype.val p (t j) = signal Subtype.val q (t j) :=
    (h' _ (ht j).le).1.symm.trans ((he j).trans (h' _ (ht j).le).2)
  intro T hT
  obtain ⟨a,b,hf⟩ := synthesis hi ht hd hc (fun i => response i.val T)
  rw [(h' T hT).1,(h' T hT).2,signal,signal,affine_signal hp hf,affine_signal hq hf]
  simp only [hsig]

theorem sparse_unique {J : Type*} [Fintype J] {t : J → ℝ}
    (ht : ∀ j, 0 < t j) (hd : Function.Injective t) (hn : s+r ≤ Fintype.card J + 1)
    (h : Sparse s D H) (g : Sparse r E G) (he : ∀ j, H (t j) = G (t j)) :
    ∀ T, 0 ≤ T → H T = G T :=
  sparse_unique_or ht hd (.inl hn) h g he

/-- At most one nonzero weight in each consecutive pair of slots. -/
theorem sparse_separated {n : ℕ} {L p : Fin n → ℝ} (hL : ∀ i, L i ∈ D) (hp : Prob p)
    (hn : n ≤ 2*s) (hs : ∀ i j, p i ≠ 0 → p j ≠ 0 → i.val / 2 = j.val / 2 → i = j) :
    Sparse s D (signal L p) := by
  classical
  let A := {i : Fin n | p i ≠ 0}
  let e : A → Fin s := fun i => ⟨i.val.val / 2,by have := i.val.isLt; omega⟩
  have hi : Function.Injective e := fun i j hij =>
    Subtype.ext (hs _ _ i.property j.property (congrArg Fin.val hij))
  have collapse (f : Fin n → ℝ) (hf : ∀ i, p i = 0 → f i = 0) :
      ∑ i : A, f i.val = ∑ i, f i := by
    have hsub : ∑ i : A, f i.val = ∑ i ∈ univ.filter (fun i => p i ≠ 0), f i :=
      (sum_subtype _ (fun i => by simp [A]) f).symm
    rw [hsub]
    exact sum_subset (filter_subset _ _) (fun i _ hi' => hf i (by simpa using hi'))
  have hw : Prob (fun i : A => p i.val) :=
    ⟨fun i => hp.1 i.val,(collapse p (fun _ => id)).trans hp.2⟩
  obtain ⟨i₀⟩ : Nonempty (Fin n) := by
    by_contra he
    haveI : IsEmpty (Fin n) := not_nonempty_iff.mp he
    simpa using hp.2
  let w := fun i : A => L i.val
  let M := Function.extend e w (fun _ => L i₀)
  have hM (i) : M i ∈ D := by
    by_cases h : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := h
      unfold M; rw [hi.extend_apply]
      exact hL _
    · unfold M; rw [Function.extend_apply' w _ _ h]
      exact hL _
  obtain ⟨q,hq,hq'⟩ := shift_catalogue M e hw
  refine ⟨M,q,hM,hq,fun T _ => ?_⟩
  rw [hq',show M ∘ e = w by funext i; exact hi.extend_apply w (fun _ => L i₀) i]
  exact (collapse (fun i => p i * response (L i) T)
    (fun i hi' => by simp [hi'])).symm

/-- Zero weights outside one parity class leave at most `s` slots. -/
theorem sparse_parity {n : ℕ} {L p : Fin n → ℝ} (hL : ∀ i, L i ∈ D) (hp : Prob p)
    (hn : n ≤ 2*s) (b : ℕ) (hs : ∀ i, i.val % 2 ≠ b → p i = 0) :
    Sparse s D (signal L p) := by
  apply sparse_separated hL hp hn
  intro i j hi hj h
  have h₁ := mt (hs i) hi
  have h₂ := mt (hs j) hj
  exact Fin.ext (by omega)

end Kasumi.Thermal.Free
#print axioms Kasumi.Thermal.Free.sparse_union
#print axioms Kasumi.Thermal.Free.sparse_unique_or
#print axioms Kasumi.Thermal.Free.sparse_unique
#print axioms Kasumi.Thermal.Free.sparse_separated
#print axioms Kasumi.Thermal.Free.sparse_parity
