import ImpactBlockingViolations

/-! Every tuple has at most four essential positions. A position is essential
when deleting it strictly increases the optimum. The statement counts positions
even when the sampled indices repeat. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Sample
open Quadratic Set
open Classical

variable {ι : Type*} {d : Data ι} {m : ℕ}

def critical (d : Data ι) (f : Fin (m+1) → ι) (j : Fin (m+1)) : Prop :=
  score d f < score d (f ∘ j.succAbove)

theorem first (d : Data ι) (f : Fin m → ι) (i : ι) :
    critical d (Fin.cons i f) 0 ↔ changes d f i := by
  rw [critical,Fin.succAbove_zero]
  have he : (Fin.cons i f : Fin (m+1) → ι) ∘ Fin.succ = f := by
    funext k
    exact Fin.cons_succ _ _ _
  rw [he]
  rfl

theorem delete_perm (f : Fin (m+1) → ι) (e : Equiv.Perm (Fin (m+1))) (j : Fin (m+1)) :
    range ((f ∘ e) ∘ j.succAbove) = range (f ∘ (e j).succAbove) := by
  ext x
  constructor
  · rintro ⟨k,rfl⟩
    obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq
      (show e (j.succAbove k) ≠ e j from e.injective.ne (Fin.succAbove_ne j k))
    exact ⟨l,congrArg f hl⟩
  rintro ⟨l,rfl⟩
  obtain ⟨z,hz⟩ := e.surjective ((e j).succAbove l)
  have he : z ≠ j := by
    rintro rfl
    exact Fin.succAbove_ne _ _ hz.symm
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq he
  exact ⟨k,congrArg f ((congrArg e hk).trans hz)⟩

variable [NeZero m]

theorem perm (d : Data ι) (f : Fin (m+1) → ι) (e : Equiv.Perm (Fin (m+1))) (j : Fin (m+1)) :
    critical d (f ∘ e) j ↔ critical d f (e j) := by
  rw [critical,critical,congruent d (e.surjective.range_comp f),congruent d (delete_perm f e j)]

theorem essential (d : Data ι) (f : Fin (m+1) → ι) :
    (Finset.univ.filter (critical d f)).card ≤ 4 := by
  obtain ⟨g,hg⟩ := compressed d f
  have h : Finset.univ.filter (critical d f) ⊆ Finset.univ.image g := by
    intro j hj
    have hc := (Finset.mem_filter.mp hj).2
    by_contra hn
    apply not_le.mpr hc
    rw [← hg]
    apply mono
    rintro _ ⟨k,rfl⟩
    obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq
      (show g k ≠ j by intro he; exact hn (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,he⟩))
    exact ⟨l,congrArg f hl⟩
  exact (Finset.card_le_card h).trans (Finset.card_image_le.trans (by simp))

end Kasumi.Impact.Envelope.Blocking.Sample
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.first
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.delete_perm
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.perm
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.essential
