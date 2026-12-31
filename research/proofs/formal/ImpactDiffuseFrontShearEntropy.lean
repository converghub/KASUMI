import ImpactDiffuseFrontShearExperiment

/-!
Entropy transport of the actual moving and shearing solid. The bulk source vanishes and the
physical surface source remains strictly positive on the entire plane.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (j : Bool) (x : X)

def entropyFlux (k : Slot) (z : X) := mass (body D P j) k z * ent D j (z 2)

theorem entropy_regular (k : Slot) : ContDiff ℝ 1 (entropyFlux D P j k) :=
  (mass_regular D P j k).mul ((ent_smooth D j).comp (contDiff_apply ℝ ℝ (2:Slot)))

theorem entropy_interior : density (entropyFlux D P) j x = 0 := by
  unfold density divergence
  apply Finset.sum_eq_zero
  intro k _
  apply Crossing.unchanged x ((entropy_regular D P j k).differentiable le_rfl x)
  intro t
  rw [entropyFlux,entropyFlux,mass_invariant]
  by_cases h : k = 2
  · subst k
    have hm : mass (body D P j) 2 x = 0 := mul_zero _
    rw [hm,zero_mul,zero_mul]
  simp [ray,basis,Pi.single_apply,h,Ne.symm h]

theorem entropy_normal :
    normal (entropyFlux D P) (Curved.shock D.speed) j x = D.m*ent D j (x 2) := by
  change Flow.through _ _ _ = _
  rw [Flow.area_normal (Curved.shock_frame D.speed x),one_mul]
  change Interface.normal (fun k z => mass (body D P j) k z * ent D j (z 2)) x ν D.speed = _
  rw [Interface.normal_mul (mass (body D P j)) (fun z => ent D j (z 2)),Interface.normal_mass,
    flow_rate]

theorem entropy_face :
    jump (entropyFlux D P) ∘ meet (Curved.shock D.speed) (.leaf false) (.leaf true) =
      entropyGain D := by
  funext y
  simp only [Function.comp_def,jump,meet,near,point,entropy_normal,Curved.shock_face]
  rfl

theorem entropy_weak :
    Weak (readout (halves D) (entropyFlux D P))
      (area (Curved.shock D.speed) (entropyGain D)) := by
  have hs : Smooth (halves D) (entropyFlux D P) :=
    ⟨entropy_regular D P false,entropy_regular D P true⟩
  have he : account (density (entropyFlux D P)) (jump (entropyFlux D P)) (halves D) =
      area (Curved.shock D.speed) (entropyGain D) := by
    funext φ
    simp only [halves,account,splice,volumeTerm,entropy_interior,zero_mul,integral_zero,
      zero_add,entropy_face]
  rw [← he]
  exact global_weak hs

theorem entropy_inequality (φ : Scalar) (ht : Test φ) (hp : 0 ≤ φ) :
    (∫ x, Wedge.work φ (readout (halves D) (entropyFlux D P)) x) ≤ 0 := by
  have ha : 0 ≤ area (Curved.shock D.speed) (entropyGain D) φ :=
    integral_nonneg (fun y => mul_nonneg (entropy_strict D y).le (hp _))
  linarith only [ha,(entropy_weak D P).equation φ ht]

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.entropy_regular
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.entropy_interior
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.entropy_normal
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.entropy_face
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.entropy_weak
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.entropy_inequality
