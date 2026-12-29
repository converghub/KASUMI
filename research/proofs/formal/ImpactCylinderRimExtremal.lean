import ImpactCylinderRimGram
import ImpactCylinderRimNoise

/-! The simultaneous optimum is lexicographic. The scalar floors hold
for any number of frames. The vector floor holds for five frames including
the center, which the mass floor forces. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

variable {V : Fin 5 → Vec} {E P M a ε : ℝ}

theorem remove_center (h : Width V E P M) (j : Fin 5) (hj : V j = 0) :
    Width (centered (V ∘ j.succAbove)) E P M := by
  intro x hx
  apply h
  intro i
  refine Fin.succAboveCases j ?_ (fun k => ?_) i
  · rw [hj]
    exact hx 0
  exact hx k.succ

theorem extremal_rows (ha : 0 < a) (h : Width V E P M) (hc : Capped V a)
    (hm : M ≤ 4/(3*a^2)) :
    1 ≤ E ∧ M = 4/(3*a^2) ∧ (1/a)^2 ≤ P^2 ∧
      (P^2 ≤ (1/a)^2 → Tetrahedral V a) := by
  obtain ⟨j,hj⟩ := has_center h hc hm
  have hw := remove_center h j hj
  have hr : Capped (V ∘ j.succAbove) a := fun i => hc (j.succAbove i)
  exact ⟨limits_energy h,le_antisymm hm (limits_mass ha h hc),limits_momentum ha hw hr,
    fun hp => ⟨j,hj,simplex_of_extremal ha hw hr hp⟩⟩

theorem extremal_geometry {F : Samples → Rows} (ha : 0 < a) (hε : 0 < ε)
    (h : Robust V F ε E P M) (hc : Capped V a) :
    1 ≤ E ∧ 4/(3*a^2) ≤ M ∧
    (M ≤ 4/(3*a^2) → (1/a)^2 ≤ P^2 ∧ (P^2 ≤ (1/a)^2 → Tetrahedral V a)) := by
  have hw := necessary_width hε h
  exact ⟨limits_energy hw,limits_mass ha hw hc,
    fun hm => (extremal_rows ha hw hc hm).2.2⟩

theorem optimal_design (ha : 0 < a) (hε : 0 < ε) :
    Capped (tetra a) a ∧ Robust (tetra a) (decode a) ε 1 (1/a) (4/(3*a^2)) ∧
    Tetrahedral (tetra a) a := by
  have hc : Capped (tetra a) a := (tetra_radius a).2
  have h := robust_tetra ha ε
  exact ⟨hc,h,((extremal_geometry ha hε h hc).2.2 le_rfl).2 le_rfl⟩

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.remove_center
#print axioms Kasumi.Impact.Atlas.Cylinder.extremal_rows
#print axioms Kasumi.Impact.Atlas.Cylinder.extremal_geometry
#print axioms Kasumi.Impact.Atlas.Cylinder.optimal_design
