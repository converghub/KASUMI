import ImpactRailSlip

/-! Matched longitudinal motion does not require the liquid and solid
to have equal caloric equations. A common pressure-density secant suffices.
The additional upstream caloric data are useful for the inverse problem. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine
open Crossing (Profile Params Side up down)
open Curved (shock)

structure Rig where
  d : Drive
  p : Params
  D : ℝ
  o : Shot
  pressure : o.p = (up p).p
  jump : o.p + o.d = (down p).p
  material : Bool → Fluid
  fits : ∀ b, Fits o (material b)

variable (r : Rig) (b j : Bool)

def sideState := if j then down r.p else up r.p
def phase := if j then (r.material b).post r.o.d r.o.rise.le else r.material b
def density := if j then r.o.ρ * r.o.r else r.o.ρ
def stretchJ := if j then r.o.r⁻¹ else 1
def initial := r.D + r.o.speed
def speed := if j then initial r - r.o.piston else initial r
def stressRise := (r.o.p + r.o.d/2) * r.o.piston

theorem phase_density : (phase r b j).ρ = density r j := by
  cases j
  · exact (r.fits b).density
  change (r.material b).ρ * (r.material b).r r.o.d = _
  rw [(r.fits b).density,(r.fits b).r]
  rfl

theorem phase_pressure : (phase r b j).p = (sideState r j).p := by
  cases j
  · exact (r.fits b).pressure.trans r.pressure
  change (r.material b).p + r.o.d = _
  rw [(r.fits b).pressure,r.jump]
  rfl

theorem phase_energy : internal (phase r b j) =
    if j then r.o.e + stressRise r / r.o.Z else r.o.e := by
  cases j
  · exact (r.fits b).energy
  exact (r.fits b).downstream

theorem phase_mass : density r j * stretchJ r j = r.o.ρ := by
  cases j
  · exact mul_one _
  change r.o.ρ * r.o.r * r.o.r⁻¹ = _
  rw [mul_assoc,mul_inv_cancel₀ (zero_lt_one.trans r.o.r_gt).ne',mul_one]

theorem density_pos : 0 < density r j := by
  rw [←phase_density r false j]
  exact (phase r false j).density

theorem stretch_pos : 0 < stretchJ r j := by
  cases j
  · exact one_pos
  exact inv_pos.mpr (zero_lt_one.trans r.o.r_gt)

theorem plane_speed : initial r - (r.material b).s r.o.d = r.D := by
  rw [initial,(r.fits b).s,add_sub_cancel_right]

theorem branch_speed : initial r - (r.material b).v r.o.d = speed r true := by
  rw [(r.fits b).v]
  rfl

theorem stress_power : (r.material b).input r.o.d = stressRise r := by
  rw [Fluid.input,(r.fits b).pressure,(r.fits b).v]
  rfl

theorem work_split :
    (r.material b).work r.o.d = stressRise r - r.o.loss (r.material b).g.γ := by
  rw [Fluid.work,stress_power,(r.fits b).heat]

theorem shock_pos : 0 < r.o.loss (r.material b).g.γ := by
  rw [←(r.fits b).heat]
  exact Fluid.heat_pos _ r.o.rise

def layers := pair r.d (phase r b j) (speed r j) (stretchJ r j) b
def air (f : Profile) := Film.mirror (Crossing.branch f r.p (sideState r j) r.D)
def frictionHeat := density r j * r.d.ν * r.d.α * r.d.V

theorem lip_heat : slip r.d (phase r b j) = frictionHeat r j := by
  rw [slip,phase_density]
  rfl

theorem friction_pos_layer : 0 < frictionHeat r j := by
  rw [←lip_heat r false]
  exact slip_pos _ _

theorem slip_stronger : frictionHeat r true = r.o.r * frictionHeat r false := by
  simp [frictionHeat,density]
  ring

theorem heating_grows : frictionHeat r false < frictionHeat r true := by
  rw [slip_stronger]
  exact lt_mul_of_one_lt_left (friction_pos_layer r false) r.o.r_gt

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.phase_density
#print axioms Kasumi.Impact.Atlas.Rail.phase_pressure
#print axioms Kasumi.Impact.Atlas.Rail.phase_energy
#print axioms Kasumi.Impact.Atlas.Rail.phase_mass
#print axioms Kasumi.Impact.Atlas.Rail.density_pos
#print axioms Kasumi.Impact.Atlas.Rail.stretch_pos
#print axioms Kasumi.Impact.Atlas.Rail.plane_speed
#print axioms Kasumi.Impact.Atlas.Rail.branch_speed
#print axioms Kasumi.Impact.Atlas.Rail.stress_power
#print axioms Kasumi.Impact.Atlas.Rail.work_split
#print axioms Kasumi.Impact.Atlas.Rail.shock_pos
#print axioms Kasumi.Impact.Atlas.Rail.lip_heat
#print axioms Kasumi.Impact.Atlas.Rail.friction_pos_layer
#print axioms Kasumi.Impact.Atlas.Rail.slip_stronger
#print axioms Kasumi.Impact.Atlas.Rail.heating_grows
