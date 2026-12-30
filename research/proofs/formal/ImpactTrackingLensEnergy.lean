import ImpactTrackingLensRest
import ImpactTrackingLensShock

/-! Local caloric densities and through-fluxes in the frame moving with the front. The lower liquid retains a pressure offset in both expressions. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (g : Lens) (j : Bool)
variable {T L a b : ℝ}


def airEnergy (r : Rig) (j : Bool) := (Rail.sideState r j).p / (r.p.γ-1)
def layerEnergy (r : Rig) (j : Bool) :=
  Rail.density r j * internal (Rail.phase r false j)

def layerSpeed (r : Rig) (j : Bool) := Rail.speed r j - r.D
def gasSpeed (r : Rig) (j : Bool) := r.p.M / (Rail.sideState r j).m

theorem gas_flux_speed : (Rail.sideState r j).a = gasSpeed r j := by
  cases j
  · change r.p.M = r.p.M/1
    exact (div_one _).symm
  change (Crossing.down r.p).a = r.p.M / (Crossing.down r.p).m
  rw [← gas_downstream r,gas_speed,gas_acceleration]
  ring

theorem energy_volume (b : Bool) :
    (Rail.phase r b j).ρ * internal (Rail.phase r b j) = layerEnergy r j := by
  rw [layerEnergy,Rail.phase_density,Rail.phase_energy,Rail.phase_energy]

theorem beam (x : X) :
    current (Rail.air r j f) 0 x = 2 * airEnergy r j ∧
    current (Rail.air r j f) 1 x - r.D * current (Rail.air r j f) 0 x =
      2 * gasSpeed r j * airEnergy r j * f.u (x 2) ∧
    current (Rail.air r j f) 2 x = 0 ∧ current (Rail.air r j f) 3 x = 0 := by
  have hu := f.pos (x 2)
  have hρ : 0 < Crossing.density f (Rail.sideState r j) x :=
    div_pos (Rail.sideState r j).density (sq_pos_of_pos hu)
  have hg := sub_pos.mpr r.p.exponent
  simp only [current,Fintype.sum_bool,thermal,mass,Rail.air,Film.mirror,Crossing.branch,
    Crossing.temp,Crossing.speed,Crossing.ν,gas_flux_speed,airEnergy]
  simp only [show (1:Slot) = (0:Axis).succ from rfl,
    show (2:Slot) = (1:Axis).succ from rfl,show (3:Slot) = (2:Axis).succ from rfl,
    Fin.cases_zero,Fin.cases_succ,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  norm_num
  constructor <;> field_simp <;> ring

theorem offset_beam (x : X) :
    current (Rim.liquid r f c j) 0 x = 2 * (airEnergy r j + Rim.gap c) ∧
    current (Rim.liquid r f c j) 1 x - r.D * current (Rim.liquid r f c j) 0 x =
      2 * gasSpeed r j * (airEnergy r j + Rim.gap c) * f.u (x 2) ∧
    current (Rim.liquid r f c j) 2 x = 0 ∧ current (Rim.liquid r f c j) 3 x = 0 := by
  have hu := f.pos (x 2)
  have hρ : 0 < Crossing.density f (Rail.sideState r j) x :=
    div_pos (Rail.sideState r j).density (sq_pos_of_pos hu)
  have hg := sub_pos.mpr r.p.exponent
  simp only [current,Fintype.sum_bool,thermal,mass,Rim.liquid,Offset.region,Film.mirror,
    Offset.branch,Crossing.branch,Crossing.temp,Crossing.speed,Crossing.ν,gas_flux_speed,airEnergy]
  simp only [show (1:Slot) = (0:Axis).succ from rfl,
    show (2:Slot) = (1:Axis).succ from rfl,show (3:Slot) = (2:Axis).succ from rfl,
    Fin.cases_zero,Fin.cases_succ,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  norm_num
  constructor <;> field_simp <;> ring

theorem hot_beam (b : Bool) (x : X) :
    current (Rail.layers r b j) 0 x = 2 * layerEnergy r j ∧
    current (Rail.layers r b j) 1 x - r.D * current (Rail.layers r b j) 0 x =
      2 * layerSpeed r j * layerEnergy r j ∧
    current (Rail.layers r b j) 2 x = Rail.density r j *
      (Rail.exported r.d b true x + Rail.exported r.d b false x) ∧
    current (Rail.layers r b j) 3 x = 2*layerEnergy r j *
      (r.d.α * ((x 2)^2/2 + r.d.ν * x 0) + Rail.offset r.d b) := by
  simp only [current,Fintype.sum_bool,thermal,mass,Rail.layers,Rail.pair,Rail.body,axial,
    Rail.shearSpeed,Film.sign,layerSpeed,←energy_volume r j b,Rail.phase_density]
  simp only [show (1:Slot) = (0:Axis).succ from rfl,
    show (2:Slot) = (1:Axis).succ from rfl,show (3:Slot) = (2:Axis).succ from rfl,
    Fin.cases_zero,Fin.cases_succ,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  norm_num
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.gas_flux_speed
#print axioms Kasumi.Impact.Atlas.TrackingLens.energy_volume
#print axioms Kasumi.Impact.Atlas.TrackingLens.beam
#print axioms Kasumi.Impact.Atlas.TrackingLens.offset_beam
#print axioms Kasumi.Impact.Atlas.TrackingLens.hot_beam
