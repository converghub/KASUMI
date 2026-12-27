import RawRankSharp
import Mathlib.Combinatorics.Hall.Finite

/-! Reduce matching to the ranks of at most a quadratic number of intervals.
Intervals need not be comparable in endpoint order. Copies count separately. -/
namespace Kasumi.Window
open Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {a b : ι → ℚ} {p : κ → ℝ}

noncomputable def pointSet (p : κ → ℝ) (l u : ℚ) :=
  univ.filter fun k => (l:ℝ) ≤ p k ∧ p k ≤ (u:ℝ)

def blockSet (a b : ι → ℚ) (l u : ℚ) :=
  univ.filter fun i => l ≤ a i ∧ b i ≤ u

noncomputable def eligible (a b : ι → ℚ) (p : κ → ℝ) (i : ι) := pointSet p (a i) (b i)

def Enough (a b : ι → ℚ) (p : κ → ℝ) :=
  ∀ i j, a i ≤ b j → #(blockSet a b (a i) (b j)) ≤ #(pointSet p (a i) (b j))

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem admit_iff {k : κ} {i : ι} :
    k ∈ eligible a b p i ↔ (a i:ℝ) ≤ p k ∧ p k ≤ b i := by
  simp [eligible,pointSet]

omit [DecidableEq ι] [DecidableEq κ] in
theorem fits_inside {i : ι} {l u : ℚ} (hi : i∈blockSet a b l u) :
    eligible a b p i ⊆ pointSet p l u := by
  obtain ⟨_,hl,hu⟩ := mem_filter.mp hi
  intro k hk
  obtain ⟨he,hf⟩ := admit_iff.mp hk
  exact mem_filter.mpr ⟨mem_univ _,(Rat.cast_le.mpr hl).trans he,hf.trans (Rat.cast_le.mpr hu)⟩

omit [DecidableEq ι] in
theorem necessary (h : ∀ s : Finset ι, #s ≤ #(s.biUnion (eligible a b p))) :
    Enough a b p := by
  intro i j _
  apply (h _).trans
  apply card_le_card
  intro k hk
  obtain ⟨t,ht,hk⟩ := mem_biUnion.mp hk
  exact fits_inside ht hk

omit [Fintype ι] [DecidableEq ι] in
theorem split_at_point {s : Finset ι} {k : κ} {i j : ι}
    (hi : i∈s) (hj : j∈s) (hl : (a i:ℝ) ≤ p k) (hu : p k ≤ (b j:ℝ))
    (hk : k∉s.biUnion (eligible a b p)) :
    (s.filter fun r => (b r:ℝ) < p k) ⊂ s ∧ (s.filter fun r => p k < (a r:ℝ)) ⊂ s ∧
    ∀ r∈s, (b r:ℝ) < p k ∨ p k < (a r:ℝ) := by
  refine ⟨(ssubset_iff_of_subset (filter_subset ..)).mpr ⟨j,hj,fun e =>
    (not_lt.mpr hu) (mem_filter.mp e).2⟩,
    (ssubset_iff_of_subset (filter_subset ..)).mpr ⟨i,hi,fun e =>
    (not_lt.mpr hl) (mem_filter.mp e).2⟩,?_⟩
  intro r hr
  by_contra! h
  exact hk (mem_biUnion.mpr ⟨r,hr,admit_iff.mpr ⟨h.2,h.1⟩⟩)

end Kasumi.Window
#print axioms Kasumi.Window.admit_iff
#print axioms Kasumi.Window.fits_inside
#print axioms Kasumi.Window.necessary
#print axioms Kasumi.Window.split_at_point
