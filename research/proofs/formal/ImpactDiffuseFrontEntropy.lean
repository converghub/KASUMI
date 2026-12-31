import ImpactDiffuseFrontExperiment

/-!
Physical entropy as a distribution. Production vanishes on each open side and is a strictly
positive density on the entire shock surface. There is no conductivity or entropy flux from
thermal exchange in this example.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (j : Bool) (x : X)

def halves : Patch Bool := .split (Curved.shock D.speed) (.leaf false) (.leaf true)

def entropyFlux (k : Slot) (x : X) := mass (body D j) k x * ent D j (x 2)
def entropyGain (y : Vec) := D.m*ent D true (y 1) - D.m*ent D false (y 1)

theorem selected :
    (select (mesh D) x).phase () = body D (select (halves D) x) := by
  simp only [mesh,halves,select]
  split <;> rfl

theorem entropy_regular (k : Slot) : ContDiff ℝ 1 (entropyFlux D j k) :=
  (contDiff_const (c:=mass (body D j) k 0)).mul
    ((ent_smooth D j).comp (contDiff_apply ℝ ℝ (2:Slot)))

theorem entropy_interior : density (entropyFlux D) j x = 0 := by
  unfold density divergence
  apply Finset.sum_eq_zero
  intro k _
  apply Crossing.unchanged x ((entropy_regular D j k).differentiable le_rfl x)
  intro t
  by_cases h : k = 2
  · subst k
    have hm (z : X) : mass (body D j) 2 z = 0 := mul_zero _
    rw [entropyFlux,entropyFlux,hm,hm,zero_mul,zero_mul]
  simp [entropyFlux,mass,body,ray,basis,Pi.single_apply,h,Ne.symm h]

theorem entropy_normal :
    normal (entropyFlux D) (Curved.shock D.speed) j x = D.m*ent D j (x 2) := by
  change Flow.through _ _ _ = _
  rw [Flow.area_normal (Curved.shock_frame D.speed x),one_mul]
  change Interface.normal (fun k z => mass (body D j) k z * ent D j (z 2)) x ν D.speed = _
  rw [Interface.normal_mul (mass (body D j)) (fun z => ent D j (z 2)),Interface.normal_mass,
    flow_rate]

theorem entropy_face :
    jump (entropyFlux D) ∘ meet (Curved.shock D.speed) (.leaf false) (.leaf true) = entropyGain D := by
  funext y
  simp only [Function.comp_def,jump,meet,near,point,entropy_normal,Curved.shock_face]
  rfl

theorem entropy_strict (y : Vec) : 0 < entropyGain D y :=
  sub_pos.mpr (mul_lt_mul_of_pos_left (warming D _) D.m_pos)

theorem entropy_weak :
    Weak (readout (halves D) (entropyFlux D)) (area (Curved.shock D.speed) (entropyGain D)) := by
  have hs : Smooth (halves D) (entropyFlux D) := ⟨entropy_regular D false,entropy_regular D true⟩
  have he : account (density (entropyFlux D)) (jump (entropyFlux D)) (halves D) =
      area (Curved.shock D.speed) (entropyGain D) := by
    funext φ
    simp only [halves,account,splice,volumeTerm,entropy_interior,zero_mul,integral_zero,
      zero_add,entropy_face]
  rw [← he]
  exact global_weak hs

theorem entropy_inequality (φ : Scalar) (ht : Test φ) (hp : 0 ≤ φ) :
    (∫ x, Wedge.work φ (readout (halves D) (entropyFlux D)) x) ≤ 0 := by
  have ha : 0 ≤ area (Curved.shock D.speed) (entropyGain D) φ :=
    integral_nonneg (fun y => mul_nonneg (entropy_strict D y).le (hp _))
  linarith only [ha,(entropy_weak D).equation φ ht]

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.selected
#print axioms Kasumi.Impact.Atlas.DiffuseFront.entropy_regular
#print axioms Kasumi.Impact.Atlas.DiffuseFront.entropy_interior
#print axioms Kasumi.Impact.Atlas.DiffuseFront.entropy_normal
#print axioms Kasumi.Impact.Atlas.DiffuseFront.entropy_face
#print axioms Kasumi.Impact.Atlas.DiffuseFront.entropy_strict
#print axioms Kasumi.Impact.Atlas.DiffuseFront.entropy_weak
#print axioms Kasumi.Impact.Atlas.DiffuseFront.entropy_inequality
