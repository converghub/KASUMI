import ImpactDiffuseFrontShearSmooth

/-!
Transverse cancellations for the mass, energy and geometric constraint rows. The third
component of the actual mass current varies in time and along the propagation axis. The
thermal gradient is normal to both velocity components.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (j : Bool) (x : X)

theorem same_transverse (i : Slot) (hi : i ≠ 0) (hj : i ≠ 1) (a : ℝ) :
    (body D P j).v (ray i x a) = (body D P j).v x ∧
    (body D P j).F (ray i x a) = (body D P j).F x := by
  obtain ⟨ht,hv⟩ := parallel D P j x i hi hj a
  simp only [body,motion,fiber,ht,hv,and_self]

theorem mass_invariant (k : Slot) (t : ℝ) :
    mass (body D P j) k (ray k x t) = mass (body D P j) k x := by
  fin_cases k
  · rfl
  · rfl
  · rfl
  change (stretchX D j)⁻¹ * velocityZ D P j (ray 3 x t) = _
  rw [(parallel D P j x 3 (by decide) (by decide) t).2]
  rfl

theorem continuity : divergence (mass (body D P j)) x = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  exact Crossing.unchanged x ((body_regular D P j x).m k) (mass_invariant D P j x k)

theorem thermal_zero : divergence (thermal (body D P j)) x = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  apply Crossing.unchanged x ((body_regular D P j x).u k)
  intro t
  rw [thermal,thermal,mass_invariant]
  by_cases h : k = 2
  · subst k
    have hm : mass (body D P j) 2 x = 0 := mul_zero _
    rw [hm,zero_mul,zero_mul]
    rfl
  simp [body,DiffuseFront.body,ray,basis,Pi.single_apply,h,Ne.symm h]

theorem solenoidal : Flow.Solenoidal (body D P j) x := by
  intro _ a
  apply Finset.sum_eq_zero
  intro k _
  apply Crossing.unchanged x (Piola.column_diff (body_regular D P j x) a k)
  intro t
  have flat (i : Slot) (hi : i ≠ 0) (hj : i ≠ 1) :
      Piola.column (body D P j) a i (ray i x t) = Piola.column (body D P j) a i x := by
    rw [Piola.column,Piola.column,(same_transverse D P j x i hi hj t).2]
    rfl
  fin_cases k
  · rfl
  · rfl
  · exact flat _ (by decide) (by decide)
  exact flat _ (by decide) (by decide)

theorem momentum_tangent (i : Axis) (a : Slot) (ha : a ≠ 0) (hb : a ≠ 1) :
    dx a (momentum (body D P j) i a) x = 0 := by
  apply Crossing.unchanged x ((body_regular D P j x).p i a)
  intro t
  obtain ⟨hv,hf⟩ := same_transverse D P j x a ha hb t
  rw [momentum,momentum,mass_invariant,hv,traction,traction]
  have h : stress (body D P j) (ray a x t) i = stress (body D P j) x i := by
    funext k
    simp only [stress_formula,hf]
  rw [h]

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.same_transverse
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.mass_invariant
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.continuity
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.thermal_zero
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.solenoidal
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.momentum_tangent
