import CoupledSeams

/-! Shared interfaces for the planar transmission problem. The first spatial
coordinate is normal, the third is a tangential velocity. Physical compressive
stress P includes the background pressure. Nothing is assumed at a moving jump. -/
noncomputable section
namespace Kasumi.Impact
open Coupled

def axis : Vec := ![1,0,0]
def axial (u w : ℝ) : Vec := ![u,0,w]

structure Layer (b : Body) (ρ u P : ℝ) (w : Scalar) : Prop where
  equations : ∀ z, Equations b z 0 0
  density : ∀ z, b.ρ z = ρ
  velocity : ∀ z, b.v z = axial u (w z)
  normal : ∀ z i, stress b z i 0 = -P * axis i
  insulated : ∀ z, b.q z = 0
  work : ∀ z, reversible b z = 0
  visc : ∀ z, viscosity b z = 0

def through (C : Current) (s : ℝ) (z : X) : ℝ := C 1 z - s * C 0 z

structure JumpAt (L R : Body) (s : ℝ) (z : X) : Prop where
  mass_eq : through (mass L) s z = through (mass R) s z
  momentum_eq : ∀ i, through (momentum L i) s z = through (momentum R i) s z
  total_eq : through (total L) s z = through (total R) s z

theorem axis_unit : PhaseAffine.dot axis axis = 1 := by
  norm_num [PhaseAffine.dot,axis,Fin.sum_univ_three,Contact.last3]

theorem axis_val (v : Vec) : PhaseAffine.dot axis v = v 0 := by
  simp [PhaseAffine.dot,axis,Fin.sum_univ_three]

theorem axial_normal (u w : ℝ) : PhaseAffine.dot axis (axial u w) = u := by
  rw [axis_val]
  rfl

end Kasumi.Impact
#print axioms Kasumi.Impact.axis_unit
#print axioms Kasumi.Impact.axis_val
#print axioms Kasumi.Impact.axial_normal
