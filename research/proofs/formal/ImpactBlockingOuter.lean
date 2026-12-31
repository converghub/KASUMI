import ImpactBlockingTail

/-! A second sampling stage. Keep a mandatory set of sites between rounds,
add a random subset, and test all original sites against that small problem.
The value of any nonempty set is independent of its enumeration. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Outer
open Quadratic Set Sample
open Classical

variable {ι : Type*} {d : Data ι} {s t F : Finset ι} {i : ι} {a m : ℕ}

def sites (s : Finset ι) (j : Fin s.card) : ι := (s.equivFin.symm j).val

def optimum (d : Data ι) (s : Finset ι) := score d (sites s)

def essential (d : Data ι) (s : Finset ι) : Finset ι :=
  s.filter fun i => (s.erase i).Nonempty ∧ optimum d s < optimum d (s.erase i)

theorem enumerates (s : Finset ι) : range (sites s) = (s : Set ι) := by
  ext i
  constructor
  · rintro ⟨j,rfl⟩
    exact (s.equivFin.symm j).property
  intro hi
  exact ⟨s.equivFin ⟨i,hi⟩,by simp [sites]⟩

theorem preserves (d : Data ι) (hs : s.Nonempty) :
    ∃ g : Fin 4 → ι, range g ⊆ (s : Set ι) ∧ score d g = optimum d s := by
  letI : NeZero s.card := ⟨Finset.card_ne_zero.mpr hs⟩
  obtain ⟨f,hf⟩ := Sample.compressed d (sites s)
  refine ⟨sites s ∘ f,?_,hf⟩
  rintro _ ⟨j,rfl⟩
  exact (s.equivFin.symm (f j)).property

theorem four (d : Data ι) (hs : s.Nonempty) : (essential d s).card ≤ 4 := by
  obtain ⟨g,hg,he⟩ := preserves d hs
  have h : essential d s ⊆ Finset.univ.image g := by
    intro j hj
    obtain ⟨_,hs',hlt⟩ := Finset.mem_filter.mp hj
    letI : NeZero (s.erase j).card := ⟨Finset.card_ne_zero.mpr hs'⟩
    by_contra hn
    apply not_le.mpr hlt
    rw [← he]
    apply Sample.mono
    rw [enumerates]
    intro k hk
    refine Finset.mem_erase.mpr ⟨?_,hg hk⟩
    rintro rfl
    obtain ⟨a,rfl⟩ := hk
    exact hn (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  exact (Finset.card_le_card h).trans (Finset.card_image_le.trans (by simp))

variable [Fintype ι]

def violations (d : Data ι) (s : Finset ι) : Finset ι :=
  Finset.univ.filter fun i => optimum d (insert i s) < optimum d s

theorem outside (h : i ∈ violations d s) : i ∉ s := by
  intro hi
  have hl := (Finset.mem_filter.mp h).2
  rw [Finset.insert_eq_of_mem hi] at hl
  exact lt_irrefl _ hl

theorem changed :
    i ∈ violations d s ↔ changes d (sites s) i := by
  letI : NeZero (insert i s).card :=
    ⟨Finset.card_ne_zero.mpr ⟨i,Finset.mem_insert_self _ _⟩⟩
  have hr : range (sites (insert i s)) = range (Fin.cons i (sites s) : Fin (s.card+1) → ι) := by
    rw [enumerates]
    ext j
    constructor
    · intro hj
      rcases Finset.mem_insert.mp hj with h|h
      · exact ⟨0,h.symm⟩
      obtain ⟨k,rfl⟩ := (show j ∈ range (sites s) by rw [enumerates]; exact h)
      exact ⟨k.succ,rfl⟩
    rintro ⟨k,rfl⟩
    cases k using Fin.cases with
    | zero => exact Finset.mem_insert_self _ _
    | succ k => exact Finset.mem_insert_of_mem (s.equivFin.symm k).property
  rw [violations,Finset.mem_filter,and_iff_right (Finset.mem_univ _),optimum,
    Sample.congruent d hr]
  rfl

theorem hits [Nonempty ι] {g : Fin 4 → ι} (hg : score d g = score d id)
    (hs : s.Nonempty) (h : (violations d s).Nonempty) : ∃ j, g j ∈ violations d s := by
  letI : NeZero s.card := ⟨Finset.card_ne_zero.mpr hs⟩
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := Sample.hits hg (fun h0 => h0 i (changed.mp hi))
  exact ⟨j,changed.mpr hj⟩

end Kasumi.Impact.Envelope.Blocking.Outer
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.enumerates
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.preserves
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.four
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.outside
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.changed
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.hits
