import ImpactDiffuseFrontShearTransverse

/-!
The nonconstant transverse momentum density is accelerated by the Piola stress gradient. This
is an elastic wave, with two propagation speeds distinct from the material transport speed.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (j : Bool) (x : X)

theorem axial_stress (i : Axis) :
    stress (body D P j) x i 0 =
    (if i = 0 then -(D.A/(stretchX D j)^2) else 0) + D.k*fiber D P j x i := by
  rw [stress_formula]
  congr 1
  simp +decide [body,axial,fiber,Fin.sum_univ_three]
  have hv := (stretch_pos D j).ne'
  field_simp

theorem momentum_x (i : Axis) :
    momentum (body D P j) i 1 x =
      (stretchX D j)⁻¹ * velocity D j 0 * motion D P j x i -
      ((if i = 0 then -(D.A/(stretchX D j)^2) else 0) + D.k*fiber D P j x i) := by
  change _ - stress (body D P j) x i 0 = _
  rw [axial_stress]
  rfl

theorem acceleration :
    dx 0 (momentum (body D P j) 2 0) x = (stretchX D j)⁻¹*dx 0 (velocityZ D P j) x := by
  have hs : momentum (body D P j) 2 0 = fun z => (stretchX D j)⁻¹ * velocityZ D P j z := by
    funext z
    simp [momentum,traction,mass,body,DiffuseFront.body,motion]
  have h := along ((body_regular D P j x).p 2 0) 0
  rw [hs] at h ⊢
  exact h.unique ((along ((velocityZ_regular D P j).differentiable le_rfl x) 0).const_mul _)

theorem force :
    dx 1 (momentum (body D P j) 2 1) x =
      (stretchX D j)⁻¹ * velocity D j 0 * dx 1 (velocityZ D P j) x -
      D.k*dx 1 (tilt D P j) x := by
  have h := along ((body_regular D P j x).p 2 1) 1
  simp only [momentum_x,if_neg (show (2:Axis) ≠ 0 by decide),zero_add] at h
  exact h.unique (((along ((velocityZ_regular D P j).differentiable le_rfl x) 1).const_mul
    ((stretchX D j)⁻¹ * velocity D j 0)).sub
    ((along ((tilt_regular D P j).differentiable le_rfl x) 1).const_mul D.k))

theorem impulse_zero (i : Axis) : divergence (momentum (body D P j) i) x = 0 := by
  rw [divergence,Fin.sum_univ_four,momentum_tangent D P j x i 2 (by decide) (by decide),
    momentum_tangent D P j x i 3 (by decide) (by decide),add_zero,add_zero]
  by_cases hi : i = 2
  · subst i
    rw [acceleration,force,← add_sub_assoc,mul_assoc,← mul_add,dynamic,
      ← mul_assoc,← mul_assoc,inv_mul_cancel₀ (stretch_pos D j).ne',one_mul,sub_self]
  have ht : dx 0 (momentum (body D P j) i 0) x = 0 := by
    apply Crossing.unchanged x ((body_regular D P j x).p i 0)
    intro a
    fin_cases i <;> first | rfl | exact (hi rfl).elim
  have hs : dx 1 (momentum (body D P j) i 1) x = 0 := by
    apply Crossing.unchanged x ((body_regular D P j x).p i 1)
    intro a
    rw [momentum_x,momentum_x]
    fin_cases i <;> first | rfl | exact (hi rfl).elim
  rw [ht,hs,add_zero]

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.axial_stress
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.momentum_x
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.acceleration
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.force
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.impulse_zero
