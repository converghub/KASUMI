import ImpactAtlasInterior

/-! Flat outer walls retain their one-sided states. Axis zero gives the initial and terminal time slices. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Control
open Coupled MeasureTheory Set Filter
open scoped Topology

def plane (k : Slot) (t : ℝ) : Graph := ⟨k,fun _ => t,contDiff_const⟩

def lower (k : Slot) (t : ℝ) : Wall := ⟨plane k t,1,Or.inl rfl⟩
def upper (k : Slot) (t : ℝ) : Wall := ⟨plane k t,-1,Or.inr rfl⟩

theorem after_eq (k : Slot) (t : ℝ) : site (lower k t) = {x | t < x k} := by
  ext x
  simp [site,side,lower,plane,level]

theorem before_eq (k : Slot) (t : ℝ) : site (upper k t) = {x | x k < t} := by
  ext x
  simp [site,side,upper,plane,level]

theorem level_plane (k : Slot) (t : ℝ) (i : Slot) (x : X) :
    dx i (level (plane k t)) x = if i = k then 1 else 0 := by
  have h := along ((level_smooth (plane k t)).differentiable le_rfl x) i
  have h₁ := (((hasDerivAt_id' (0:ℝ)).mul_const (basis i k)).const_add (x k)).sub_const t
  simpa only [one_mul,basis,Pi.single_apply,eq_comm (a := k)] using
    h.unique (show HasDerivAt (fun u => level (plane k t) (ray i x u))
      (1 * basis i k) 0 from h₁)

theorem plane_work (k : Slot) (t : ℝ) (x : X) (C : Current) :
    Wedge.work (level (plane k t)) C x = C k x := by
  simp [Wedge.work,level_plane]

end Kasumi.Impact.Atlas.Control
#print axioms Kasumi.Impact.Atlas.Control.after_eq
#print axioms Kasumi.Impact.Atlas.Control.before_eq
#print axioms Kasumi.Impact.Atlas.Control.level_plane
#print axioms Kasumi.Impact.Atlas.Control.plane_work
