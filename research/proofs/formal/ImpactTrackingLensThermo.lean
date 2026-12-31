import ImpactTrackingLensRates

/-! Closed forms used by the independent caloric evaluator. The pressure offset is kept in the isentropic term and the inverse shock speed is retained in the downstream density. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

open Rail.ArcProfile (above)
open Rail.Stability (exposure)
variable (r : Rig) (f : Profile) (c : Arc) (g : Lens) {T L : ℝ}


def isentropic (a : Fluid) (d : ℝ) :=
  a.s d * a.P * (a.r d ^ (a.g.γ - 1) - 1) / (a.g.γ - 1) - a.g.pInf*a.v d

theorem work_isentropic (a : Fluid) {d : ℝ} (hd : 0 ≤ d) :
    a.work d = isentropic a d := by
  rw [Fluid.work,←a.source hd,a.formula hd,isentropic,
    Real.rpow_sub_one (a.r_pos hd).ne']
  have hm : (a.s d-a.v d) * a.r d = a.s d := by rw [mul_comm,a.mass hd]
  have hp := a.r_pos hd
  have hg := sub_pos.mpr a.g.exponent
  field_simp
  linear_combination (a.g.γ - 1)*a.P * (a.r d ^ a.g.γ) * hm

def gasState (r : Rig) := Rail.fill r.p (Crossing.gas r.p) (ρ := 1) one_pos

theorem gas_pressure : (gasState r).P = (Crossing.up r.p).p := add_zero _

theorem gas_jump : r.o.d = 2*(r.p.M^2 - 1)/(r.p.γ+1) := by
  have h := r.jump
  rw [r.pressure] at h
  exact add_left_cancel h

theorem gas_stiffness : (gasState r).K r.o.d = r.p.M^2 := by
  rw [Fluid.K,Fluid.A,Fluid.B,gas_pressure,gas_jump]
  change r.p.γ * (1/r.p.γ) + (r.p.γ + 1)/2 * _ = _
  have h := zero_lt_one.trans r.p.exponent
  field_simp
  ring

theorem gas_impedance : (gasState r).Z r.o.d = r.p.M := by
  rw [Fluid.Z,gas_stiffness,show (gasState r).ρ = 1 from rfl,one_mul,
    Real.sqrt_sq (zero_lt_one.trans r.p.incident).le]

theorem gas_speed : (gasState r).s r.o.d = r.p.M := by
  rw [Fluid.s,gas_impedance,show (gasState r).ρ = 1 from rfl,div_one]

theorem gas_ratio : (gasState r).r r.o.d = (Crossing.down r.p).m := by
  rw [Fluid.r,gas_stiffness,gas_jump]
  have h := sub_pos.mpr r.p.exponent
  have hg := zero_lt_one.trans r.p.exponent
  have he : 0 < r.p.M^2 - 2*(r.p.M^2-1)/(r.p.γ+1) := by
    rw [sub_pos,div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg h.le (sq_nonneg r.p.M)]
  rw [Crossing.down]
  dsimp only
  rw [div_eq_div_iff he.ne' (by positivity)]
  field_simp
  ring

theorem gas_acceleration :
    (gasState r).v r.o.d = r.p.M * (1-1/(Crossing.down r.p).m) := by
  have h := (gasState r).mass r.o.rise.le
  rw [gas_ratio,gas_speed] at h
  have hd := (Crossing.down r.p).density
  field_simp
  linear_combination -h

theorem gas_downstream : (gasState r).s r.o.d - (gasState r).v r.o.d =
    (Crossing.down r.p).a := by
  rw [gas_speed,gas_acceleration,show r.p.M - r.p.M * (1-1/(Crossing.down r.p).m) =
    r.p.M / (Crossing.down r.p).m by ring,Crossing.down]
  have hg := zero_lt_one.trans r.p.exponent
  have hn := zero_lt_one.trans r.p.incident
  have h := sub_pos.mpr r.p.exponent
  dsimp only
  field_simp
  ring

theorem gas_isentropic : isentropic (gasState r) r.o.d = Crossing.reversibleFactor r.p := by
  rw [isentropic,gas_speed,gas_ratio,gas_pressure,show (gasState r).g.γ = r.p.γ from rfl,
    show (gasState r).g.pInf = 0 from rfl,
    Real.rpow_sub_one (Crossing.down r.p).density.ne',
    Real.rpow_def_of_pos (Crossing.down r.p).density,Crossing.reversibleFactor,
    mul_comm (Real.log _)]
  ring

theorem gas_heat : (gasState r).heat r.o.d = Crossing.heatFactor r.p := by
  have hm := work_isentropic (gasState r) r.o.rise.le
  rw [Fluid.work,gas_isentropic,←(gasState r).source r.o.rise.le,gas_downstream,gas_speed,
    gas_pressure,←r.pressure,r.jump,r.pressure,show (gasState r).g.pInf = 0 from rfl,
    show (gasState r).g.γ = r.p.γ from rfl] at hm
  rw [Crossing.heatFactor,show (Crossing.up r.p).a = r.p.M from rfl]
  linear_combination -hm

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.work_isentropic
#print axioms Kasumi.Impact.Atlas.TrackingLens.gas_pressure
#print axioms Kasumi.Impact.Atlas.TrackingLens.gas_jump
#print axioms Kasumi.Impact.Atlas.TrackingLens.gas_stiffness
#print axioms Kasumi.Impact.Atlas.TrackingLens.gas_impedance
#print axioms Kasumi.Impact.Atlas.TrackingLens.gas_speed
#print axioms Kasumi.Impact.Atlas.TrackingLens.gas_ratio
#print axioms Kasumi.Impact.Atlas.TrackingLens.gas_acceleration
#print axioms Kasumi.Impact.Atlas.TrackingLens.gas_downstream
#print axioms Kasumi.Impact.Atlas.TrackingLens.gas_isentropic
#print axioms Kasumi.Impact.Atlas.TrackingLens.gas_heat
