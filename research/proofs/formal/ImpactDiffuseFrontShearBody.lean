import ImpactDiffuseFrontShearSystem

/-!
Finite shear of the thermoelastic branches. The first material column and the transverse
velocity vary with position and time. No auxiliary labels or body forces enter. The density,
thermodynamic fields and constitutive law are those of the underlying stratified solid.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (j : Bool) (x : X)

def fiber (x : X) : Vec := ![stretchX D j,0,tilt D P j x]
def motion (x : X) : Vec := ![velocity D j 0,0,velocityZ D P j x]
def body : Body :=
  { DiffuseFront.body D j with v := motion D P j, F := fun x => axial (fiber D P j x) }
def region : Flow.State Unit := ⟨fun _ => body D P j,0,0⟩

theorem volume_eq : Interface.volume (body D P j) x = stretchX D j :=
  specific D j x

theorem orientation : jac ((body D P j).F x) = stretchX D j := axial_jac _

theorem reference_mass : (body D P j).ρ x * jac ((body D P j).F x) = 1 := by
  rw [orientation]
  exact inv_mul_cancel₀ (stretch_pos D j).ne'

theorem flow_rate : Interface.rate (body D P j) x ν D.speed = D.m := by
  simp [Interface.rate,body,DiffuseFront.body,ν,motion,dot,Fin.sum_univ_three,trace_relative]
  rw [mul_comm D.m,←mul_assoc,inv_mul_cancel₀ (stretch_pos D j).ne',one_mul]

theorem reference : Interface.reference (body D P j) x ν = ν :=
  physical_reference D (caloric D) (fiber D P j x) (motion D P j x) 0 x (stretch_pos D j)

theorem stored_energy :
    (body D P j).W ((body D P j).F x) = D.k*(stretchX D j^2 + tilt D P j x^2 + 2)/2 := by
  change (elasticLaw D).W (axial (fiber D P j x)) = _
  rw [axial_energy]
  simp +decide [dot,fiber,Fin.sum_univ_three,sq]

theorem field : Interface.SolidState (body D P j) x ν (caloric D) (ent D j (x 2)) := by
  obtain ⟨ha,hb,_,hd,he,hf,hg,hh,_⟩ := state D j x
  refine ⟨ha,hb,(stretch_pos D j).trans_eq (orientation D P j x).symm,hd,he,hf,hg,hh,?_⟩
  funext i
  simp [Interface.viscousForce,body,DiffuseFront.body]

theorem gradient (i a : Axis) :
    grad (body D P j) x i a =
      if i = 2 ∧ a = 0 then dx 1 (velocityZ D P j) x else 0 := by
  have hy : dx (1:Axis).succ (velocityZ D P j) x = 0 :=
    (tangent D P j x _ (by decide) (by decide)).2
  have hz : dx (2:Axis).succ (velocityZ D P j) x = 0 :=
    (tangent D P j x _ (by decide) (by decide)).2
  fin_cases i
  · simp [grad,body,motion,dx]
  · simp [grad,body,motion,dx]
  fin_cases a
  · rfl
  · exact hy
  exact hz

theorem no_work : reversible (body D P j) x = 0 := by
  simp +decide [Coupled.reversible,trace,Fin.sum_univ_three,gradient]

theorem no_loss : viscosity (body D P j) x = 0 := by
  simp [viscosity,diss,body,DiffuseFront.body]

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.volume_eq
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.orientation
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.reference_mass
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.flow_rate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.reference
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.stored_energy
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.field
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.gradient
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.no_work
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.no_loss
