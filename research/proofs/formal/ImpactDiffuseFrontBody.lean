import ImpactDiffuseFrontStrata
import ImpactDiffuseFrontSolid
import ImpactCurvedGraph
import ImpactInterfacePiola

/-!
Two extensions of a variable-temperature deformable solid. Velocity, pressure and deformation
are constant on each branch. The incident and outgoing temperature fields are different smooth
functions of the transverse coordinate.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
open Rail (tilt)

def velocity (D : Regime) (j : Bool) : Vec := ![D.speed+D.m*stretchX D j,0,0]

def body (D : Regime) (j : Bool) : Body where
  ρ _ := (stretchX D j)⁻¹
  e x := D.A*(stretchX D j)⁻¹ + D.B*temp D j (x 2)
  p _ := D.A/(stretchX D j)^2
  θ x := D.B*temp D j (x 2)
  v _ := velocity D j
  F _ := tilt (stretchX D j) 0
  q _ := 0
  W := (elasticLaw D).W
  P := (elasticLaw D).P
  μ _ := 0
  ζ _ := 0
  solid := true

def region (D : Regime) (j : Bool) : Flow.State Unit := ⟨fun _ => body D j,0,0⟩

variable (D : Regime) (j : Bool) (x : X)

theorem stretch_pos : 0 < stretchX D j := by
  cases j
  · exact one_pos
  exact inv_pos.mpr D.r_pos

theorem specific : Interface.volume (body D j) x = stretchX D j := by
  simp [Interface.volume,body]

theorem orientation : jac ((body D j).F x) = stretchX D j :=
  Rail.tilt_jac _ _

theorem reference_mass : (body D j).ρ x * jac ((body D j).F x) = 1 := by
  rw [orientation]
  exact inv_mul_cancel₀ (stretch_pos D j).ne'

theorem flow_rate : Interface.rate (body D j) x ν D.speed = D.m := by
  simp [Interface.rate,body,ν,velocity,dot,Fin.sum_univ_three]
  rw [mul_comm D.m,←mul_assoc,inv_mul_cancel₀ (stretch_pos D j).ne',one_mul]

theorem physical_volume : 0 < (body D j).ρ x := inv_pos.mpr (stretch_pos D j)

theorem reference : Interface.reference (body D j) x ν = ν := by
  funext k
  fin_cases k <;> simp [Interface.reference,body,ν,tilt,Fin.sum_univ_three]
  exact inv_mul_cancel₀ (stretch_pos D j).ne'

theorem state : Interface.SolidState (body D j) x ν (caloric D) (ent D j (x 2)) := by
  refine ⟨rfl,physical_volume D j x,(stretch_pos D j).trans_eq (orientation D j x).symm,
    mul_pos D.B_pos (temp_pos D j _),?_,?_,?_,?_,?_⟩
  · rw [specific,chart,exp_ent]
    rfl
  · rw [specific]
    have ht := thermal_rate D (stretchX D j) (ent D j (x 2))
    rwa [exp_ent] at ht
  · rw [specific]
    exact pressure_rate D _ _ (stretch_pos D j)
  · simp [dot,body]
  funext i
  simp [Interface.viscousForce,body]

theorem reference_kinematics : grad (body D j) x = 0 := by
  funext i k
  simp [grad,dx,body]

theorem no_work : reversible (body D j) x = 0 := by
  simp [Coupled.reversible,reference_kinematics,trace]

theorem no_loss : viscosity (body D j) x = 0 := by
  simp [viscosity,diss,body]

theorem pressure_varies : (body D false).p x < (body D true).p x := by
  simp only [body,stretchX,if_true,Bool.false_eq_true,if_false,one_pow,div_one]
  rw [inv_pow,div_inv_eq_mul]
  exact lt_mul_of_one_lt_right D.A_pos (one_lt_pow₀ D.r_gt (by norm_num))

theorem activated : (elasticLaw D).W ((body D true).F x) < (elasticLaw D).W ((body D false).F x) := by
  simp only [body,elastic_energy]
  apply div_lt_div_of_pos_right _ (by norm_num)
  apply mul_lt_mul_of_pos_left _ D.k_pos
  simp only [stretchX,Bool.false_eq_true,if_false,if_true]
  rw [one_pow]
  exact add_lt_add_right (pow_lt_one₀ (inv_pos.mpr D.r_pos).le
    ((inv_lt_one₀ D.r_pos).mpr D.r_gt) (by norm_num)) _

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.stretch_pos
#print axioms Kasumi.Impact.Atlas.DiffuseFront.specific
#print axioms Kasumi.Impact.Atlas.DiffuseFront.orientation
#print axioms Kasumi.Impact.Atlas.DiffuseFront.reference_mass
#print axioms Kasumi.Impact.Atlas.DiffuseFront.flow_rate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.physical_volume
#print axioms Kasumi.Impact.Atlas.DiffuseFront.reference
#print axioms Kasumi.Impact.Atlas.DiffuseFront.state
#print axioms Kasumi.Impact.Atlas.DiffuseFront.reference_kinematics
#print axioms Kasumi.Impact.Atlas.DiffuseFront.no_work
#print axioms Kasumi.Impact.Atlas.DiffuseFront.no_loss
#print axioms Kasumi.Impact.Atlas.DiffuseFront.pressure_varies
#print axioms Kasumi.Impact.Atlas.DiffuseFront.activated
