import ImpactSurfaceVariation

/-! Recover the exact co-normal and normal speed from the defining space-time level. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Surface
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine

open Flow

variable (S : Sheet)

def conormal (y : Vec) : Vec :=
  ins S.k 1 (fun j => -(d j.succ S.h y))

theorem project_ray (i : Axis) (x : X) (t : ℝ) :
    project S.k.succ (ray (S.k.succ.succAbove i) x t) =
      perturbed i (project S.k.succ x) t := by
  funext j
  simp only [project,ray,perturbed,basis,step,Pi.add_apply,Pi.smul_apply,Pi.single_apply,
    Fin.succAbove_right_injective.eq_iff]

theorem tangent_level (i : Axis) (x : X) :
    dx (S.k.succ.succAbove i) (level (graph S)) x =
      -d i S.h (project S.k.succ x) := by
  have e (t : ℝ) : level (graph S) (ray (S.k.succ.succAbove i) x t) =
      x S.k.succ - S.h (perturbed i (project S.k.succ x) t) := by
    change (ray _ _ _) _ - S.h (project S.k.succ _) = _
    rw [project_ray]
    simp [ray,basis,graph,Pi.single_apply,Ne.symm (Fin.succAbove_ne S.k.succ i)]
  have h := along ((level_smooth (graph S)).differentiable le_rfl x) (S.k.succ.succAbove i)
  simp only [e] at h
  exact h.unique ((differentiate (S.smooth.of_le (by norm_num)) i _).const_sub _)

theorem time_level (x : X) :
    speed (graph S) x = d 0 S.h (project S.k.succ x) := by
  have he := tangent_level S 0 x
  rw [Fin.succ_succAbove_zero] at he
  rw [speed,he,neg_neg]

theorem spatial_level (x : X) :
    space (graph S) x = conormal S (project S.k.succ x) := by
  funext j
  by_cases hj : j = S.k
  · subst j
    rw [conormal,ins_self]
    exact transverse (graph S) x
  obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hj
  rw [conormal,ins_other,space,←Fin.succ_succAbove_succ]
  exact tangent_level S _ x

end Kasumi.Impact.Atlas.Surface
#print axioms Kasumi.Impact.Atlas.Surface.project_ray
#print axioms Kasumi.Impact.Atlas.Surface.tangent_level
#print axioms Kasumi.Impact.Atlas.Surface.time_level
#print axioms Kasumi.Impact.Atlas.Surface.spatial_level
