import ImpactBlockingAccept

/-! Accumulate every violation from accepted rounds. At least one new
member of a fixed optimal four-site support is accumulated unless the current
sample solves the full problem. Retained sites never exceed four budgets. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Outer
open Quadratic Set Sample
open Classical

variable {ι : Type*} {d : Data ι} {s t F : Finset ι} {i : ι} {a m : ℕ}

variable {g : Fin 4 → ι}

def missing (g : Fin 4 → ι) (F : Finset ι) := ((Finset.univ.image g) \ F).card

def Level (g : Fin 4 → ι) (a : ℕ) (F : Finset ι) :=
  F.card + missing g F * a ≤ 4 * a

theorem initial (g : Fin 4 → ι) : missing g ∅ ≤ 4 := by
  rw [missing,Finset.sdiff_empty]
  exact Finset.card_image_le.trans (by simp)

theorem initial_level (g : Fin 4 → ι) (a : ℕ) : Level g a ∅ := by
  rw [Level,Finset.card_empty,zero_add]
  exact Nat.mul_le_mul_right _ (initial g)

theorem subproblem_size (h : Level g a F) [Fintype ι] (hs : s ∈ choices ι m) :
    (F ∪ s).card ≤ 4*a + m := by
  have he := Finset.card_union_le F s
  rw [size hs] at he
  unfold Level at h
  omega

variable [Fintype ι]

def advance (d : Data ι) (F s : Finset ι) := F ∪ violations d (F ∪ s)

theorem exists_hit [Nonempty ι] (hg : score d g = score d id)
    (hs : (F ∪ s).Nonempty) (hv : (violations d (F ∪ s)).Nonempty) :
    missing g (advance d F s) < missing g F := by
  obtain ⟨j,hj⟩ := hits hg hs hv
  have he := outside hj
  apply Finset.card_lt_card
  constructor
  · intro i hi
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨h1,fun h3 => h2 (Finset.mem_union.mpr (Or.inl h3))⟩
  intro hn
  have h1 : g j ∈ Finset.univ.image g \ F :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j),
      fun h2 => he (Finset.mem_union.mpr (Or.inl h2))⟩
  exact (Finset.mem_sdiff.mp (hn h1)).2 (Finset.mem_union.mpr (Or.inr hj))

theorem maintained [Nonempty ι] (hg : score d g = score d id)
    (hs : (F ∪ s).Nonempty) (ha : Good d F s a) (h : Level g a F) :
    Level g a (advance d F s) := by
  by_cases hv : (violations d (F ∪ s)).Nonempty
  · have he := Nat.mul_le_mul_right a
      (show missing g (advance d F s)+1 ≤ missing g F from exists_hit hg hs hv)
    rw [add_mul,one_mul] at he
    have hh : (advance d F s).card ≤ F.card + a :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left ha _)
    unfold Level at *
    omega
  rw [advance,Finset.not_nonempty_iff_eq_empty.mp hv,Finset.union_empty]
  exact h

theorem solve (hs : s.Nonempty) (h : violations d s = ∅)
    {u : ℝ} {r : Quote} {w : Weights (Cut (Fin s.card))}
    (hw : Stationary (rows d (sites s)) u r w) :
    Stationary (width d.t d.τ d.σ d.p d.q d.A) u r (reindex (embed (sites s)) w) := by
  letI : NeZero s.card := ⟨Finset.card_ne_zero.mpr hs⟩
  apply Sample.certificate hw
  intro i hi
  have hh := changed.mpr hi
  simp only [h,Finset.not_mem_empty] at hh

end Kasumi.Impact.Envelope.Blocking.Outer
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.initial
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.initial_level
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.subproblem_size
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.exists_hit
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.maintained
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.solve
