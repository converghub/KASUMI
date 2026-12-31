import ImpactBlockingOuter

/-! Sampling without replacement, with arbitrary mandatory sites.
Charge each violated index to an essential element of an enlarged sample.
The map is injective even if the sample overlaps the mandatory set. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Outer
open Quadratic Set Sample
open Classical

variable {ι : Type*} {d : Data ι} {s t F : Finset ι} {i : ι} {a m : ℕ}

variable [Fintype ι]

def choices (ι : Type*) [Fintype ι] (m : ℕ) := (Finset.univ : Finset ι).powersetCard m

def addOne (x : Σ _ : Finset ι, ι) : Σ _ : Finset ι, ι := ⟨insert x.2 x.1,x.2⟩

theorem size (hs : s ∈ choices ι m) : s.card = m := (Finset.mem_powersetCard.mp hs).2

theorem present (hm : 0 < m) (hs : s ∈ choices ι m) : (F ∪ s).Nonempty :=
  Finset.union_nonempty.mpr (Or.inr (Finset.card_pos.mp ((size hs).symm ▸ hm)))

theorem charge (hm : 0 < m) (hs : s ∈ choices ι m) (hi : i ∈ violations d (F ∪ s)) :
    insert i s ∈ choices ι (m+1) ∧ i ∈ essential d (F ∪ insert i s) := by
  have hh := outside hi
  have hn : i ∉ s := fun h => hh (Finset.mem_union.mpr (Or.inr h))
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,?_⟩
  · rw [Finset.card_insert_of_not_mem hn,size hs]
  rw [Finset.union_insert,essential,Finset.mem_filter,Finset.erase_insert hh]
  exact ⟨Finset.mem_insert_self _ _,present hm hs,(Finset.mem_filter.mp hi).2⟩

theorem back (hm : 0 < m) (d : Data ι) (F : Finset ι) :
    (∑ s ∈ choices ι m, (violations d (F ∪ s)).card) ≤
    ∑ t ∈ choices ι (m+1), (essential d (F ∪ t)).card := by
  rw [← Finset.card_sigma,← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn addOne
  · rintro ⟨s,i⟩ h
    obtain ⟨hs,hi⟩ := Finset.mem_sigma.mp h
    exact Finset.mem_sigma.mpr (charge hm hs hi)
  rintro ⟨s,i⟩ hs ⟨t,j⟩ ht he
  have he' : i = j := congrArg (fun x => x.2) he
  subst j
  have h1 : i ∉ s :=
    fun h => outside (Finset.mem_sigma.mp hs).2 (Finset.mem_union.mpr (Or.inr h))
  have h2 : i ∉ t :=
    fun h => outside (Finset.mem_sigma.mp ht).2 (Finset.mem_union.mpr (Or.inr h))
  have he' : insert i s = insert i t := congrArg Sigma.fst he
  have he'' := congrArg (fun u : Finset ι => u.erase i) he'
  simp only [Finset.erase_insert h1,Finset.erase_insert h2] at he''
  rw [he'']

theorem mean (hm : 0 < m) (d : Data ι) (F : Finset ι) :
    (∑ s ∈ choices ι m, (violations d (F ∪ s)).card) * (m+1) ≤
      (choices ι m).card * (Fintype.card ι - m) * 4 := by
  have h1 := back hm d F
  have h2 := Finset.sum_le_card_nsmul (choices ι (m+1))
    (fun s => (essential d (F ∪ s)).card) 4
    (fun s hs => four d (present (Nat.succ_pos _) hs))
  apply (Nat.mul_le_mul_right (m+1) (h1.trans h2)).trans
  rw [smul_eq_mul,choices,choices,Finset.card_powersetCard,Finset.card_powersetCard,
    Finset.card_univ,mul_right_comm,Nat.choose_succ_right_eq]

end Kasumi.Impact.Envelope.Blocking.Outer
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.size
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.present
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.charge
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.back
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.mean
