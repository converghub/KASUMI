import ImpactSurfaceFrame

/-! The intrinsic flux of surface momentum is the negative translational stress. Stored energy has the opposite sign convention for time. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Surface
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine

variable {S : Sheet}

def momentumFlow (E : Energy S) : Axis → Current3 :=
  Fin.insertNth (α := fun _ => Current3) S.k (-E.P) (fun j => -stress E j.succ)

def energyFlow (E : Energy S) := stress E 0

theorem momentum_axis (E : Energy S) : momentumFlow E S.k = -E.P :=
  Fin.insertNth_apply_same (α := fun _ => Current3) _ _ _

theorem momentum_other (E : Energy S) (j : Fin 2) :
    momentumFlow E (S.k.succAbove j) = -stress E j.succ :=
  Fin.insertNth_apply_succAbove (α := fun _ => Current3) _ _ _ _

theorem momentum_regular (E : Energy S) (i j : Axis) :
    ContDiff ℝ 1 (momentumFlow E i j) := by
  by_cases hi : i = S.k
  · subst i
    rw [momentum_axis]
    exact (E.regular j).neg
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hi
  rw [momentum_other]
  exact (stress_smooth E _ _).neg

theorem div_neg {C : Current3} (h : ∀ i, ContDiff ℝ 1 (C i)) (x : Vec) :
    div (-C) x = -div C x := by
  have hd (i : Axis) : d i ((-C) i) x = -d i (C i) x :=
    (differentiate (h i).neg i x).unique (differentiate (h i) i x).neg
  simp only [div,hd,Finset.sum_neg_distrib]

theorem momentum_div (E : Energy S) (i : Axis) (y : Vec) :
    div (momentumFlow E i) y = potential E y * conormal S y i := by
  by_cases hi : i = S.k
  · subst i
    rw [momentum_axis,div_neg E.regular,conormal,ins_self,mul_one,potential]
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
  rw [momentum_other,div_neg (stress_smooth E _),divergence_stress,conormal,ins_other]
  ring

theorem energy_div (E : Energy S) (y : Vec) :
    div (energyFlow E) y = potential E y * d 0 S.h y := by
  rw [energyFlow,divergence_stress,mul_comm]

end Kasumi.Impact.Atlas.Surface
#print axioms Kasumi.Impact.Atlas.Surface.momentum_axis
#print axioms Kasumi.Impact.Atlas.Surface.momentum_other
#print axioms Kasumi.Impact.Atlas.Surface.momentum_regular
#print axioms Kasumi.Impact.Atlas.Surface.div_neg
#print axioms Kasumi.Impact.Atlas.Surface.momentum_div
#print axioms Kasumi.Impact.Atlas.Surface.energy_div
