import ImpactDiffuseFrontBody

/-!
Verification of the eighteen bulk laws. Thermal stratification is orthogonal to the motion, so
internal energy and entropy are both advected at zero bulk production.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
open Rail (tilt)
variable (D : Regime) (j : Bool) (x : X)

theorem constant_momentum (i : Axis) (k : Slot) :
    momentum (body D j) i k = fun _ => momentum (body D j) i k 0 := by
  funext z
  cases k using Fin.cases <;> simp only [momentum,traction,Fin.cases_succ,Fin.cases_zero,stress,
    reference_kinematics,mass,body,zero_mul,mul_zero]

theorem smooth : Flow.smooth_all (region D j) := by
  let b := body D j
  have hp (i : Axis) (k : Slot) : ContDiff ℝ 1 (momentum b i k) := by
    rw [constant_momentum]
    exact contDiff_const
  have hm (k : Slot) : ContDiff ℝ 1 (mass b k) :=
    contDiff_const (c := mass b k 0)
  have he : ContDiff ℝ 1 b.e := contDiff_const.add
    (contDiff_const.mul ((regular_temp D j).comp (contDiff_apply ℝ ℝ (2:Slot))))
  have hu (k : Slot) : ContDiff ℝ 1 (thermal b k) :=
    ((hm k).mul he).add (contDiff_const (c := Fin.cases (motive := fun _ => ℝ) 0 (b.q 0) k))
  intro _ q k
  cases q with
  | mass => exact hm k
  | impulse i => exact hp i k
  | column i => exact contDiff_const (c := Piola.column b i k 0)
  | strain i l => exact contDiff_const (c := Piola.evolution b i l k 0)
  | caloric => exact hu k
  | energy =>
    exact ((hu k).add ((hm k).mul (contDiff_const (c := b.W (b.F 0) - kinetic b 0)))).add
      (ContDiff.sum (s := Finset.univ) fun i _ => (hp i k).mul (contDiff_const (c := b.v 0 i)))

theorem body_regular : Regular (body D j) x := by
  have h := smooth D j ()
  exact ⟨(elasticLaw D).potential,fun i => differentiableAt_const (velocity D j i),
    fun i a => differentiableAt_const (tilt (stretchX D j) 0 i a),
    fun k => (h .mass k).differentiable le_rfl x,
    fun i k => (h (.impulse i) k).differentiable le_rfl x,
    fun k => (h .caloric k).differentiable le_rfl x,
    fun k => (h .energy k).differentiable le_rfl x⟩

theorem mass_zero : divergence (mass (body D j)) x = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  change dx k (fun _ => mass (body D j) k 0) x = 0
  simp [dx]

theorem impulse_zero (i : Axis) : divergence (momentum (body D j) i) x = 0 := by
  unfold divergence
  apply Finset.sum_eq_zero
  intro k _
  rw [constant_momentum]
  simp [dx]

theorem material_zero : advect (body D j) x = 0 := by
  funext i a
  simp [advect,dF,dx,body]

theorem thermal_zero : divergence (thermal (body D j)) x = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  apply Crossing.unchanged x ((body_regular D j x).u k)
  intro t
  by_cases h : k = 2
  · subst k
    have hm (z : X) : mass (body D j) 2 z = 0 := mul_zero _
    rw [thermal,thermal,hm,hm,zero_mul,zero_mul]
    rfl
  simp [thermal,mass,body,ray,basis,Pi.single_apply,h,Ne.symm h]

theorem energy_zero : divergence (total (body D j)) x = 0 := by
  rw [transport (body_regular D j x),thermal_zero,mass_zero,material_zero,reference_kinematics]
  simp [impulse_zero,contract]

theorem solenoidal : Flow.Solenoidal (body D j) x := by
  intro _ k
  apply Finset.sum_eq_zero
  intro l _
  change dx l (fun _ => Piola.column (body D j) k l 0) x = 0
  simp [dx]

theorem interior : Flow.Interior (region D j) x := by
  have h : PhaseDrag.Law (0 : Unit → Unit → ℝ) := ⟨fun _ _ => rfl,fun _ _ => le_rfl⟩
  refine ⟨⟨h,h,fun i => ?_⟩,fun _ => solenoidal D j x⟩
  have hr : resistance (region D j) x i = 0 := by
    funext k
    simp [region,resistance,PhaseDrag.force,PhaseDrag.lap]
  have he : energySource (region D j) x i = 0 := by simp [region,energySource,PhaseDrag.lap]
  rw [hr,he]
  refine ⟨body_regular D j x,physical_volume D j x,le_rfl,le_rfl,
    mass_zero D j x,fun k => ?_,energy_zero D j x,fun i k => ?_⟩
  · simpa only [Pi.zero_apply,neg_zero] using impulse_zero D j x k
  change advect (body D j) x i k = _ * stretch (grad (body D j) x) _ _ _
  simp [material_zero,reference_kinematics,stretch]

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.constant_momentum
#print axioms Kasumi.Impact.Atlas.DiffuseFront.smooth
#print axioms Kasumi.Impact.Atlas.DiffuseFront.body_regular
#print axioms Kasumi.Impact.Atlas.DiffuseFront.mass_zero
#print axioms Kasumi.Impact.Atlas.DiffuseFront.impulse_zero
#print axioms Kasumi.Impact.Atlas.DiffuseFront.material_zero
#print axioms Kasumi.Impact.Atlas.DiffuseFront.thermal_zero
#print axioms Kasumi.Impact.Atlas.DiffuseFront.energy_zero
#print axioms Kasumi.Impact.Atlas.DiffuseFront.solenoidal
#print axioms Kasumi.Impact.Atlas.DiffuseFront.interior
