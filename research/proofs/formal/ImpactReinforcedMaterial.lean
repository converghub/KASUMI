import ImpactReinforcedControl
import ImpactArmourBound
import ImpactRimControl

/-! One prescribed potential and its first derivative on the solid of
each coupled rig. The material is fixed before choosing location, trace,
heat capacity label, background profile, or surface geometry. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Crossing (Profile)
open Rail (Rig)

variable (r : Rig) (f : Profile) (c : Rim.Arc) (w : ℝ)

def material : Material :=
  ⟨Rail.Armour.energy w r.d.k,Rail.Armour.piola w r.d.k,Rail.Armour.potential w r.d.k⟩

def weight := Rail.Armour.explicitWeight r.d (r.material true)
def margin := Rail.Armour.explicitMargin r.d (r.material true)

def rail := mesh (material r w) (Rail.mesh r f)
def rim := mesh (material r w) (Rim.mesh r f c)
def layers (j : Bool) := state (material r w) (Rail.layers r true j)

theorem weight_pos : 0 < weight r := (Rail.Armour.explicit_weight_spec _ _).1
theorem margin_pos : 0 < margin r := (Rail.Armour.explicit_weight_spec _ _).2.1

theorem objective (Q F : Mat) (hQ : gram Q Q = eye) (hJ : jac Q = 1) :
    (material r w).W (stretch Q F) = (material r w).W F :=
  Rail.Armour.objective _ _ _ _ hQ hJ

theorem nonnegative (hw : weight r ≤ w) (F : Mat) :
    0 ≤ (material r w).W F :=
  Rail.Armour.nonneg ((weight_pos r).le.trans hw) r.d.stiffness.le F

theorem solid_material (j i : Bool) :
    ((layers r w j).phase i).solid = true ∧
    ((layers r w j).phase i).W = (material r w).W ∧
    ((layers r w j).phase i).P = (material r w).P := ⟨rfl,rfl,rfl⟩

theorem layer_fits (b j : Bool) : Fits (material r w) (Rail.layers r b j) := by
  intro i hs x
  change b = true at hs
  subst b
  change Rail.Armour.energy w r.d.k (Rail.tilt (Rail.stretchJ r j) (Rail.angle r.d x)) =
      Rail.reinforced r.d.k (Rail.tilt (Rail.stretchJ r j) (Rail.angle r.d x)) ∧
    Rail.Armour.piola w r.d.k (Rail.tilt (Rail.stretchJ r j) (Rail.angle r.d x)) =
      Rail.reinforcedPiola r.d.k (Rail.tilt (Rail.stretchJ r j) (Rail.angle r.d x))
  rw [Rail.Armour.energy_tilt,Rail.reinforced_tilt,Rail.Armour.piola_tilt,
    Rail.reinforced_piola_tilt]
  exact ⟨rfl,rfl⟩

theorem rail_fits : Every (Fits (material r w)) (Rail.mesh r f) :=
  Rail.regions r f (fun _ _ h => False.elim (Bool.false_ne_true h)) (layer_fits r w)

theorem rim_fits : Every (Fits (material r w)) (Rim.mesh r f c) :=
  Rim.extend r f c (rail_fits r f w) (fun _ _ h => False.elim (Bool.false_ne_true h))

theorem rail_loads (S : Material) : Preserves S (Rail.loads r f) (Rail.loads r f) :=
  fun _ => rfl

theorem rim_loads (S : Material) : Preserves S (Rim.loads r f c) (Rim.loads r f c) :=
  fun _ => rfl

theorem rail_law : Flow.CoupledLaw (rail r f w) (Rail.loads r f) (Rail.domain r.d) :=
  coupled (rail_fits r f w) (rail_loads r f _) (Rail.law r f)

theorem rim_law : Flow.CoupledLaw (rim r f c w) (Rim.loads r f c) (Rim.domain r c) :=
  coupled (rim_fits r f c w) (rim_loads r f c _) (Rim.law r f c)

theorem rail_distribution : Flow.Distribution (rail r f w) (Rail.loads r f) (Rail.domain r.d) :=
  (distribution_iff (rail_fits r f w) (rail_loads r f _)).mpr (Rail.distribution r f)

theorem rim_distribution : Flow.Distribution (rim r f c w) (Rim.loads r f c) (Rim.domain r c) :=
  (distribution_iff (rim_fits r f c w) (rim_loads r f c _)).mpr (Rim.distribution r f c)

theorem rail_smooth : Flow.SmoothFlux (rail r f w) :=
  smooth_mesh (rail_fits r f w) (Rail.smooth r f)

theorem rim_smooth : Flow.SmoothFlux (rim r f c w) :=
  smooth_mesh (rim_fits r f c w) (Rim.smooth r f c)

theorem rail_measurable : Flow.MeasurableHeat (rail r f w) (Rail.loads r f) :=
  measurable (rail_fits r f w) (rail_loads r f _) (Rail.measurable r f)

theorem rim_measurable : Flow.MeasurableHeat (rim r f c w) (Rim.loads r f c) :=
  measurable (rim_fits r f c w) (rim_loads r f c _) (Rim.measurable r f c)

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.weight_pos
#print axioms Kasumi.Impact.Atlas.Reinforced.margin_pos
#print axioms Kasumi.Impact.Atlas.Reinforced.objective
#print axioms Kasumi.Impact.Atlas.Reinforced.nonnegative
#print axioms Kasumi.Impact.Atlas.Reinforced.solid_material
#print axioms Kasumi.Impact.Atlas.Reinforced.layer_fits
#print axioms Kasumi.Impact.Atlas.Reinforced.rail_fits
#print axioms Kasumi.Impact.Atlas.Reinforced.rim_fits
#print axioms Kasumi.Impact.Atlas.Reinforced.rail_loads
#print axioms Kasumi.Impact.Atlas.Reinforced.rim_loads
#print axioms Kasumi.Impact.Atlas.Reinforced.rail_law
#print axioms Kasumi.Impact.Atlas.Reinforced.rim_law
#print axioms Kasumi.Impact.Atlas.Reinforced.rail_distribution
#print axioms Kasumi.Impact.Atlas.Reinforced.rim_distribution
#print axioms Kasumi.Impact.Atlas.Reinforced.rail_smooth
#print axioms Kasumi.Impact.Atlas.Reinforced.rim_smooth
#print axioms Kasumi.Impact.Atlas.Reinforced.rail_measurable
#print axioms Kasumi.Impact.Atlas.Reinforced.rim_measurable
