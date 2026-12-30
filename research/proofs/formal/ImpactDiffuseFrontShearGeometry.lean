import ImpactDiffuseFrontShearTransverse

/-!
The finite deformation evolves by the true velocity gradient. Its rate is nonzero on any open
side where the vorticity is nonzero.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (j : Bool) (x : X)

theorem stretch_rate (i a : Axis) :
    stretch (grad (body D P j) x) ((body D P j).F x) i a =
      if i = 2 ∧ a = 0 then dx 1 (velocityZ D P j) x * stretchX D j else 0 := by
  by_cases hi : i = 2
  · subst i
    simp only [stretch,Fin.sum_univ_three,gradient]
    fin_cases a <;> simp +decide [body,axial,fiber]
  simp [stretch,gradient,hi]

theorem moving : advect (body D P j) x 2 0 =
    (stretchX D j)⁻¹*(dx 0 (tilt D P j) x + velocity D j 0 * dx 1 (tilt D P j) x) := by
  rw [advect,Fin.sum_univ_four]
  have he (k : Slot) : dF (body D P j) k x 2 0 = dx k (tilt D P j) x := rfl
  simp only [he,(tangent D P j x 2 (by decide) (by decide)).1,
    (tangent D P j x 3 (by decide) (by decide)).1,mul_zero,add_zero]
  change (stretchX D j)⁻¹*1*dx 0 (tilt D P j) x +
    (stretchX D j)⁻¹*velocity D j 0*dx 1 (tilt D P j) x = _
  rw [mul_one,mul_assoc,←mul_add]

theorem kinematics (i a : Axis) :
    advect (body D P j) x i a =
      (body D P j).ρ x * stretch (grad (body D P j) x) ((body D P j).F x) i a := by
  rw [stretch_rate]
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    rw [moving,kinematic,mul_comm (stretchX D j)]
    rfl
  rename_i h
  have hz (k : Slot) : dF (body D P j) k x i a = 0 := by
    by_cases ha : a = 0
    · subst a
      have hi : i ≠ 2 := fun hi => h ⟨hi,rfl⟩
      fin_cases i
      · change dx k (fun _ => stretchX D j) x = _
        simp [dx]
      · change dx k (fun _ => (0:ℝ)) x = _
        simp [dx]
      exact (hi rfl).elim
    simp [dF,body,axial,ha,dx]
  simp [advect,hz]

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.stretch_rate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.moving
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.kinematics
