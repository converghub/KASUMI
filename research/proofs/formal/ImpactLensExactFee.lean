import ImpactLensExactInverse

/-! Separate the single shock row which costs p+2 before scaling, from the remaining four rows whose costs depend only on geometry. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface


variable {K : Type} [Field K] [LinearOrder K] (m : Modes K)

def massCost (p : K) (i : Fin 5) := ∑ j, |decodeRows m p i j|

def peak := max (max (massCost m 0 1) (massCost m 0 2))
  (max (massCost m 0 3) (massCost m 0 4))

variable (M : Modes ℝ) {p k : ℝ}

theorem nonshock {i : Fin 5} (hi : i ≠ 0) (p : K) : massCost m p i = massCost m 0 i := by
  fin_cases i
  · exact absurd rfl hi
  all_goals rfl

theorem threshold (k : ℝ) :
    peak M ≤ k ↔ ∀ i, i ≠ 0 → massCost M 0 i ≤ k := by
  rw [peak,max_le_iff,max_le_iff,max_le_iff]
  refine ⟨fun h i hi => ?_,fun h => ⟨⟨h 1 (by decide),h 2 (by decide)⟩,
    ⟨h 3 (by decide),h 4 (by decide)⟩⟩⟩
  fin_cases i
  · exact absurd rfl hi
  · exact h.1.1
  · exact h.1.2
  · exact h.2.1
  exact h.2.2

theorem shock_cost (hp : 0 < p) : massCost M p 0 = p+2 := by
  simp [massCost,decodeRows,shockRow,Fin.sum_univ_five,abs_of_pos (add_pos hp one_pos)]
  ring

theorem all_cost (hp : 0 < p) (k : ℝ) :
    (∀ i, massCost M p i ≤ k) ↔ max (p+2) (peak M) ≤ k := by
  rw [max_le_iff,threshold]
  refine ⟨fun h => ⟨(shock_cost M hp).ge.trans (h _),fun i hi => ?_⟩,fun h i => ?_⟩
  · rw [← nonshock M hi p]; exact h _
  rcases eq_or_ne i 0 with rfl|hi
  · rw [shock_cost M hp]; exact h.1
  rw [nonshock M hi p]
  exact h.2 i hi

theorem maximum_cost (hp : 0 < p) : ∃ i, massCost M p i = max (p+2) (peak M) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (massCost M p) Finset.univ_nonempty
  exact ⟨i,((all_cost M hp _).mpr le_rfl i).antisymm
    ((all_cost M hp _).mp (fun j => hi j (Finset.mem_univ _)))⟩

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.nonshock
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.threshold
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.shock_cost
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.all_cost
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.maximum_cost
