import ImpactAppMaterialBounds

/-! The two material selections have the same first variation on the actual traces. They differ in a measured transverse second variation. The viscosity limit is a boundary value. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.AppMaterial
open Coupled MeasureTheory Set PhaseAffine Control

open Stability

variable {r : Rig} {z : Inputs}

theorem same (r : Rig) (w : ℝ) (J G : ℝ) :
    (Reinforced.material r w).W (tilt J G) = reinforced r.d.k (tilt J G) ∧
    (Reinforced.material r w).P (tilt J G) = reinforcedPiola r.d.k (tilt J G) := by
  simp only [Reinforced.material,Armour.energy_tilt,reinforced_tilt,
    Armour.piola_tilt,reinforced_piola_tilt,and_self]

theorem packet (r : Rig) (w : ℝ) (f : Crossing.Profile) (c : Rim.Arc) :
    Every (Reinforced.Fits (Reinforced.material r w)) (Rim.mesh r f c) :=
  Rim.extend r f c (regions r f (fun _ _ hs => False.elim (Bool.false_ne_true hs))
    (Reinforced.layer_fits r w)) (fun _ _ hs => False.elim (Bool.false_ne_true hs))

theorem allocation (r : Rig) (w : ℝ) (f : Crossing.Profile) (c : Rim.Arc)
    (ws : List Wall) (a b q : ℝ) :
    Window.report r f c (Reinforced.material r w) ws a b q = arcBook r f c ws a b q :=
  Reinforced.ledger_eq (packet r w f c) (Window.preserves f c r _ _) _ _ _

theorem selected (h : Legal z) (v : Models (rig h)) (j i : Bool)
    (x : X) (hy : x 2 < 2) :
    Window.rankTest (rig h) (Reinforced.material (rig h) (coefficient z)) v j i x hy
      Reinforced.polarization Reinforced.direction 0 = (transverse z:ℝ) := by
  rw [Window.rankTest]
  change Reinforced.secondVariation
    ((Reinforced.layers (rig h) (coefficient z) j).phase i) x _ _ _ _ _ _ = _
  rw [Reinforced.stiffness_thermal,transverse,Rat.cast_mul,Rat.cast_mul,Rat.cast_ofNat]
  rfl

theorem endpoint (h : Legal z) (x : X) :
    (0 < visc (rig h).d true x ↔ x 0 < (limit z:ℝ)) ∧
    (visc (rig h).d true x = 0 ↔ x 0 = (limit z:ℝ)) := by
  rw [(times h).1]
  let d := (rig h).d
  change (0 < d.ν-d.k*x 0 ↔ x 0 < d.ν/d.k) ∧ (d.ν-d.k*x 0 = 0 ↔ x 0 = d.ν/d.k)
  rw [lt_div_iff₀' d.stiffness,eq_div_iff d.stiffness.ne',sub_pos,sub_eq_zero,
    mul_comm (x 0),eq_comm (a := d.ν)]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem original (r : Rig) (v : Models r) (j i : Bool) (x : X) (hy : x 2 < 2)
    (a b : Vec) (u : ℝ) :
    Window.rankTest r (Reinforced.material r 1) v j i x hy a b u =
      deriv (deriv (testedLine v j hy i a b u)) 0 := by
  unfold Window.rankTest Reinforced.secondVariation testedLine
  change deriv (deriv (Interface.Germ.rankEnergy (Armour.energy 1 r.d.k) _ _ _ _ a b u)) 0 = _
  rw [(Armour.original r.d.k).1]
  rfl

theorem positive_test (h : Legal z) (v : Models (rig h)) (j i : Bool) (x : X)
    (ht : 0 < x 0) (hu : x 0 < (durationBound z:ℝ)) (hl : 1 ≤ x 2) (hy : x 2 < 2)
    (a b : Vec) (u : ℝ) (hn : (a ≠ 0 ∧ b ≠ 0) ∨ u ≠ 0) :
    0 < Window.rankTest (rig h) (Reinforced.material (rig h) (coefficient z)) v
      j i x hy a b u := by
  by_cases hw : z.certified = true
  · rw [durationBound,if_pos hw,(times h).1,Reinforced.window,
      lt_div_iff₀' (rig h).d.stiffness] at hu
    have hw' : Reinforced.weight (rig h) ≤ (coefficient z:ℝ) := by
      rw [coefficient,if_pos hw,(design_spec h).1]
    exact Window.positive (Window.direct hw') (x := x) ⟨ht,hu,hy⟩ hl v j i a b u hn
  rw [durationBound,if_neg hw,(times h).2] at hu
  rw [coefficient,if_neg hw,Rat.cast_one,original]
  exact strong v j hy i ht hu hl a b u hn

end Kasumi.Impact.Atlas.Rail.AppMaterial
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.same
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.packet
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.allocation
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.selected
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.endpoint
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.original
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.positive_test
