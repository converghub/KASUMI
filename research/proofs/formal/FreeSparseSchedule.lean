import FreeSparseGrid
import FreeSparseSigns

/-! The two restrictions on the number of possible modes combine by
a minimum: `2s` from sparsity, or the size of the entire allowed set.
Only distinct strictly positive reading times count. -/
noncomputable section
namespace Kasumi.Thermal.Free
open Finset PhaseAffine
open Continuum (X)
open StiffPhase (EOS)

variable {J : Type*} [Fintype J] {t : J → ℝ} {T : ℝ} {s m : ℕ} {D : Set ℝ}

def times (t : J → ℝ) := (univ.image t).erase 0

theorem positive_schedule (ht : ∀ j, 0 ≤ t j) (hm : (times t).card = m) :
    ∃ u : Fin m → ℝ, (∀ i, 0 < u i) ∧ Function.Injective u ∧
      (∀ i, u i ∈ Set.range t) ∧ (∀ j, t j = 0 ∨ t j ∈ Set.range u) := by
  let u := (times t).orderEmbOfFin hm
  have hu (i) : u i ≠ 0 ∧ u i ∈ Set.range t := by
    have h := (times t).orderEmbOfFin_mem hm i
    simpa only [mem_image,mem_univ,true_and,Set.mem_range,u] using mem_erase.mp h
  refine ⟨u,fun i => ?_,u.injective,fun i => (hu i).2,fun j => ?_⟩
  · obtain ⟨j,hj⟩ := (hu i).2
    exact lt_of_le_of_ne ((ht j).trans_eq hj) (hu i).1.symm
  · apply or_iff_not_imp_left.mpr
    intro h
    rw [show Set.range u = ↑(times t) from range_orderEmbOfFin _ hm]
    exact mem_erase.mpr ⟨h,mem_image_of_mem _ (mem_univ j)⟩

theorem catalogue (h : ↑(m+1) < D.encard) :
    ∃ L : Fin (m+2) → ℝ, (∀ i, L i ∈ D) ∧ StrictMono L := by
  have he : ↑(m+2) ≤ D.encard := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (ENat.add_one_le_iff (ENat.coe_ne_top (m+1))).mpr h
  obtain ⟨A,hA,hc⟩ := Set.exists_subset_encard_eq he
  let F := Set.finite_of_encard_eq_coe hc
  have hF : F.toFinset.card = m+2 := by
    exact_mod_cast F.encard_eq_coe_toFinset_card.symm.trans hc
  exact ⟨F.toFinset.orderEmbOfFin hF,fun i =>
    hA (F.mem_toFinset.mp (orderEmbOfFin_mem _ _ i)),(orderEmbOfFin _ _).strictMono⟩

/-- At most `s` active rates on either side, even with repeated or zero
measurements. The same pair works for every unobserved positive time. -/
theorem sparse_schedule_pair {L : Fin (m+2) → ℝ} (hL : ∀ i, L i ∈ D) (hl : StrictMono L)
    (hn : m+2 ≤ 2*s) (ht : ∀ j, 0 ≤ t j) (hm : (times t).card = m) :
    ∃ p q, Prob p ∧ Prob q ∧ Sparse s D (signal L p) ∧ Sparse s D (signal L q) ∧
      (∀ j, signal L p (t j) = signal L q (t j)) ∧
      (∀ T : ℝ, 0 < T → T ∉ Set.range t → signal L p T ≠ signal L q T) ∧
      (∀ f, PairBound (fun j i => response (L i) (t j)) 0 f (|dot p f - dot q f|/2)) := by
  obtain ⟨u,hu,hd,h₁,h₂⟩ := positive_schedule ht hm
  obtain ⟨p,q,hp,hq,hp',hq',he,hnew,hbest⟩ := sparse_frontier hL hl hn hu hd
  refine ⟨p,q,hp,hq,hp',hq',fun j => ?_,fun T hT hF => ?_,fun f v w hv hw hvw => ?_⟩
  · rcases h₂ j with h | ⟨i,h⟩
    · simp [h,signal,dot,response_zero]
    · rw [←h,he]
  · exact hnew T hT (fun i hi => hF (hi ▸ (h₁ i)))
  · apply hbest f v w hv hw
    intro i
    obtain ⟨j,hj⟩ := h₁ i
    simpa only [see,hj,Pi.zero_apply] using hvw j

/-- Blind recovery for any allowed set of real rates, finite or infinite.
The two cardinal comparisons express a single minimum. -/
theorem sparse_schedule (ht : ∀ j, 0 ≤ t j) (hT : 0 ≤ T) :
    CanRead s D t T ↔ T = 0 ∨ T ∈ Set.range t ∨
       2*s ≤ (times t).card + 1 ∨ D.encard ≤ ↑((times t).card + 1) := by
  rw [canRead_iff]
  constructor
  · intro h
    by_contra! hn
    obtain ⟨hne,hout,hs,hc⟩ := hn
    obtain ⟨L,hL,hl⟩ := catalogue hc
    obtain ⟨p,q,_,_,h₁,h₂,he,hnew,_⟩ :=
      sparse_schedule_pair hL hl (by omega : (times t).card+2 ≤ 2*s) ht rfl
    exact hnew T (hT.lt_of_ne hne.symm) hout (h _ _ h₁ h₂ he)
  · rintro (rfl|⟨j,rfl⟩|hc) H G hH hG he
    · obtain ⟨_,_,_,_,hh⟩ := hH
      obtain ⟨_,_,_,_,hg⟩ := hG
      simp [hh 0 le_rfl,hg 0 le_rfl,signal,dot,response_zero]
    · exact he j
    · obtain ⟨u,hu,hd,h₁,_⟩ := positive_schedule ht rfl
      refine sparse_unique_or hu hd (by simpa [two_mul] using hc) hH hG (fun i => ?_) T hT
      obtain ⟨j,hj⟩ := h₁ i
      rw [←hj,he]

end Kasumi.Thermal.Free
#print axioms Kasumi.Thermal.Free.positive_schedule
#print axioms Kasumi.Thermal.Free.catalogue
#print axioms Kasumi.Thermal.Free.sparse_schedule_pair
#print axioms Kasumi.Thermal.Free.sparse_schedule
