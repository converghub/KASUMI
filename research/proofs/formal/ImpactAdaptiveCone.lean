import ImpactAdaptiveFrontier
import ImpactHullAdaptive
import ImpactHullMach

/-! There are translates of every bounded cube inside the physical image. Constants do not depend on observation time, the grid or material units. -/
noncomputable section
namespace Kasumi.Impact.Port.Adaptive
open Cone Finset

open Atlas.Cylinder Hull.Acquisition
open Atlas.Realization (Admissible Tail)
open Design (Grid Channel)
variable {T p a B t s : ℝ} {x v : Heat} {d : Grid} {n : ℕ} {R : EightVector}
variable {e y : Channel → ℝ} {tree : Survey Channel n}


def goals (T : ℝ) (d : Grid) (j : Fin 8) : Heat →ₗ[ℝ] ℝ where
  toFun x := lift (meshStep T d.n) d.m d.n d.j x j
  map_add' := by
    intro x z
    fin_cases j <;> simp [lift,space,time] <;> ring
  map_smul' := by
    intro c x
    fin_cases j <;> simp [lift,space,time] <;> ring

theorem initial (T : ℝ) (d : Grid) (x : Heat) (j : Fin 5) :
    goals T d (j.castLE (by decide)) x = x j := by
  fin_cases j <;> rfl

def core (a : ℝ) : Heat := ![2*a,2*a,8*a,40*a,2*a]

theorem cube (ha : 0 < a) (hv : ∀ i, |v i| ≤ a) :
    Admissible (core a+v) := by
  have hh := abs_le.mp (hv 0)
  have hd := abs_le.mp (hv 1)
  have hf := abs_le.mp (hv 2)
  have hs := abs_le.mp (hv 3)
  have hl := abs_le.mp (hv 4)
  simp [Admissible,Tail,core]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

def region : Set Heat := {x | Admissible x}

theorem space_at (T : ℝ) (d : Grid) (ha : 0 < a) :
    Room (goals T d) region (core a) a := by
  intro v hv
  exact cube ha (fun i => (initial T d v i) ▸ hv (i.castLE (by decide)))

theorem deep (T : ℝ) (d : Grid) : Thick (goals T d) region :=
  fun _ ha => ⟨_,space_at T d ha⟩

end Kasumi.Impact.Port.Adaptive
#print axioms Kasumi.Impact.Port.Adaptive.initial
#print axioms Kasumi.Impact.Port.Adaptive.cube
#print axioms Kasumi.Impact.Port.Adaptive.space_at
#print axioms Kasumi.Impact.Port.Adaptive.deep
