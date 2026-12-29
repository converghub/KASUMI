import ImpactAtlasPlane

/-! Opening and closing a spatial cell in time. One-sided states also cover a discontinuity exactly on an observation slice. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Control
open Coupled MeasureTheory Set Filter
open scoped Topology

variable {α : Type}

def slab (a b : ℝ) (ws : List Wall) : List Wall := lower 0 a :: upper 0 b :: ws

def slice (p : Patch α) (C : α → Current) (ws : List Wall) (w : Wall) :=
  ∫ y, (visible w ws).indicator
    (fun y => C (near w.g w.s p y) 0 (face w.g y)) y

def exterior (p : Patch α) (C : α → Current) (ws : List Wall) (a b : ℝ) :=
  net p C ws ({x : X | a < x 0 ∧ x 0 < b}.indicator (fun _ => 1))

theorem slab_domain (a b : ℝ) (ws : List Wall) :
    cell (slab a b ws) = {x | a < x 0 ∧ x 0 < b} ∩ cell ws := by
  ext x
  simp [slab,cell,after_eq,before_eq,and_assoc]

theorem lower_sees {a b : ℝ} (hab : a < b) (ws : List Wall) :
    visible (lower 0 a) (upper 0 b::ws) = visible (lower 0 a) ws := by
  have h (y : Vec) : level (plane 0 b) (face (plane 0 a) y) < 0 := by
    simpa [level,face,plane,ins_self] using sub_neg.mpr hab
  have he (y : Vec) : y ∈ inclusion (lower 0 a) (upper 0 b) := by
    norm_num [inclusion,lower,upper,look,(h y).ne]
    exact (h y).le
  ext y
  exact ⟨fun hy => hy.2,fun hy => ⟨he y,hy⟩⟩

theorem faces_of_slab (p : Patch α) (C : α → Current) {a b : ℝ} (hab : a < b)
    (ws : List Wall) :
    net p C (slab a b ws) (fun _ => 1) =
      slice p C ws (upper 0 b) - slice p C ws (lower 0 a) + exterior p C ws a b := by
  have hu (y : Vec) : face (upper 0 b).g y ∈ site (lower 0 a) := by
    rw [after_eq]
    simpa only [upper,plane,face,mem_setOf,ins_self] using hab
  have h : site (lower 0 a) ∩ site (upper 0 b) = {x : X | a < x 0 ∧ x 0 < b} := by
    rw [after_eq,before_eq]; rfl
  have he (t s : ℝ) : actual C (plane 0 t) s p =
      fun y => C (near (plane 0 t) s p y) 0 (face (plane 0 t) y) := by
    funext y
    exact plane_work _ _ _ _
  have h₁ : outgoing (lower 0 a) (upper 0 b::ws) p C (fun _ => 1) =
      -slice p C ws (lower 0 a) := by
    simp only [outgoing,area,inside,lower_sees hab,slice,mul_one]
    simp [lower,he]
  have h₂ : outgoing (upper 0 b) ws p C ((site (lower 0 a)).indicator (fun _ => 1)) =
      slice p C ws (upper 0 b) := by
    simp only [outgoing,area,inside,indicator_of_mem (hu _),slice,mul_one]
    simp [upper,he]
  simp only [slab,net,h₁,h₂,restrict_twice,h,exterior]
  ring

end Kasumi.Impact.Atlas.Control
#print axioms Kasumi.Impact.Atlas.Control.slab_domain
#print axioms Kasumi.Impact.Atlas.Control.lower_sees
#print axioms Kasumi.Impact.Atlas.Control.faces_of_slab
