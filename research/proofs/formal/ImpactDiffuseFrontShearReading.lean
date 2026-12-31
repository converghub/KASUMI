import ImpactDiffuseFrontShearJump

/-!
Shock calorimetry is determined by the mass rate and the thermodynamic traces. The transverse
wave carries mechanical energy but does not change the mixed state or the amount of shock
heating for a fixed candidate material law.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (j : Bool) (x : X)

open Calorimetry (law)

theorem split_rates :
    Calorimetry.split (body D P false) (body D P true) x ν D.speed 1
      (ent D false (x 2)) (ent D true (x 2)) (caloric D) = rates D := by
  rw [←DiffuseFront.split_rates D x]
  simp only [Calorimetry.split,Interface.isentropic,Interface.heating,flow_rate,volume_eq,
    DiffuseFront.flow_rate,specific]

theorem mixed_coordinate :
    Calorimetry.sample (body D P false) (body D P true) x ν D.speed 1 1
      (ent D false (x 2)) (ent D true (x 2)) = ⟨D.m,hiddenState D (x 2)⟩ := by
  rw [←DiffuseFront.mixed_coordinate D x]
  simp only [Calorimetry.sample,Interface.Germ.mixed,flow_rate,volume_eq,
    DiffuseFront.flow_rate,specific]

theorem measured (hx : OnPlane D x) :
    Calorimetry.Reading (occupied D) (stable D) (Curved.shock D.speed) x
      (body D P false) (body D P true) (rates D) ⟨D.m,hiddenState D (x 2)⟩ := by
  rw [←split_rates D P x,←mixed_coordinate D P x]
  exact .solid (Curved.shock_frame D.speed x) one_pos (encode_trace D false x)
    (encode_trace D true x) (shock D P x hx)

variable {G : Plane → ℝ} (hg : law (DiffuseFront.experiment D) G)

theorem transfer (hx : OnPlane D x) :
    Interface.SolidFront (body D P false) (body D P true) x ν D.speed (alternative hg)
      (ent D false (x 2)) (ent D true (x 2)) :=
  Interface.Germ.transfer_front (shock D P x hx)
    (Calorimetry.tagged_match (stable D) hg one_pos (encode_trace D false x))
    (Calorimetry.tagged_match (stable D) hg one_pos (encode_trace D true x))

theorem physical_pair :
    Interface.isentropic (body D P false) (body D P true) x ν D.speed (alternative hg)
        (ent D false (x 2)) (ent D true (x 2)) = frontWork D G (x 2) ∧
    Interface.heating (body D P false) (body D P true) x ν D.speed (alternative hg)
        (ent D false (x 2)) (ent D true (x 2)) = frontHeat D G (x 2) := by
  have h := DiffuseFront.physical_pair D hg x
  simp only [Interface.isentropic,Interface.heating,DiffuseFront.flow_rate,specific] at h
  simp only [Interface.isentropic,Interface.heating,flow_rate,volume_eq]
  exact h

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.split_rates
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.mixed_coordinate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.measured
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.transfer
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.physical_pair
