import ImpactDiffuseFrontShearSignal

/-!
Superposition of the two independent shear modes. Their exact equations are the transverse
entries of the geometric transport law and of the momentum law, respectively. Both phase
velocities differ from the material velocity.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (j : Bool) (x : X)

def tilt (x : X) := signal D j (fast D) P.plus x + signal D j (slow D) P.minus x
def velocityZ (x : X) := D.c*(signal D j (slow D) P.minus x - signal D j (fast D) P.plus x)
def frontTilt (t : ℝ) := P.plus.value t + P.minus.value t
def frontVelocity (t : ℝ) := D.c*(P.minus.value t-P.plus.value t)

theorem trace_values (hx : OnPlane D x) :
    tilt D P j x = frontTilt P (x 0) ∧ velocityZ D P j x = frontVelocity D P (x 0) := by
  simp only [tilt,velocityZ,signal,phase_trace D j _ x hx,frontTilt,frontVelocity,and_self]

theorem tilt_regular : ContDiff ℝ 1 (tilt D P j) :=
  (regular D j _ _).add (regular D j _ _)

theorem velocityZ_regular : ContDiff ℝ 1 (velocityZ D P j) :=
  contDiff_const.mul ((regular D j _ _).sub (regular D j _ _))

theorem tilt_dx (i : Slot) :
    dx i (tilt D P j) x =
      dx i (signal D j (fast D) P.plus) x + dx i (signal D j (slow D) P.minus) x :=
  (along ((tilt_regular D P j).differentiable le_rfl x) i).unique
    ((along ((regular D j _ _).differentiable le_rfl x) i).add
      (along ((regular D j _ _).differentiable le_rfl x) i))

theorem velocityZ_dx (i : Slot) :
    dx i (velocityZ D P j) x =
      D.c*(dx i (signal D j (slow D) P.minus) x - dx i (signal D j (fast D) P.plus) x) :=
  (along ((velocityZ_regular D P j).differentiable le_rfl x) i).unique
    (((along ((regular D j _ _).differentiable le_rfl x) i).sub
      (along ((regular D j _ _).differentiable le_rfl x) i)).const_mul _)

theorem tangent (i : Slot) (hi : i ≠ 0) (hj : i ≠ 1) :
    dx i (tilt D P j) x = 0 ∧ dx i (velocityZ D P j) x = 0 := by
  simp [tilt_dx,velocityZ_dx,signal_flat D j _ _ x i hi hj]

theorem parallel (i : Slot) (hi : i ≠ 0) (hj : i ≠ 1) (a : ℝ) :
    tilt D P j (ray i x a) = tilt D P j x ∧
    velocityZ D P j (ray i x a) = velocityZ D P j x := by
  simp only [tilt,velocityZ,signal_constant D j _ _ x i hi hj,and_self]

theorem kinematic :
    dx 0 (tilt D P j) x + velocity D j 0*dx 1 (tilt D P j) x =
      stretchX D j*dx 1 (velocityZ D P j) x := by
  have hf := signal_transport D j _ P.plus x (fast_pos D)
  have hs := signal_transport D j _ P.minus x (slow_pos D)
  rw [show velocity D j 0 = D.speed+D.m*stretchX D j from rfl,tilt_dx,tilt_dx,velocityZ_dx]
  unfold propagation fast slow at *
  linear_combination hf + hs

theorem dynamic :
    dx 0 (velocityZ D P j) x + velocity D j 0*dx 1 (velocityZ D P j) x =
      stretchX D j*D.k*dx 1 (tilt D P j) x := by
  have hf := signal_transport D j _ P.plus x (fast_pos D)
  have hs := signal_transport D j _ P.minus x (slow_pos D)
  rw [show velocity D j 0 = D.speed+D.m*stretchX D j from rfl,velocityZ_dx,velocityZ_dx,tilt_dx,Regime.k]
  unfold propagation fast slow at *
  linear_combination D.c*hs - D.c*hf

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.trace_values
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.tilt_regular
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.velocityZ_regular
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.tilt_dx
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.velocityZ_dx
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.tangent
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.parallel
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.kinematic
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.dynamic
