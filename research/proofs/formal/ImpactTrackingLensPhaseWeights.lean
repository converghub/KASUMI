import ImpactTrackingLensPhaseRates
import ImpactTrackingLensLedger

/-! Signed phase masks can be chosen independently for heat and pressure work. Basis masks recover the four actual shock contributions. Uniform masks recover the two full ledger entries. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

open Rail.AppMaterial (Inputs Legal rig vessel vortex coefficient tracking read)
open Rail.Stability (heat cap Models)
open Reinforced (material experiment)

variable {z : Inputs} (h : Legal z) {q : ℝ}


theorem phase_integral (r : Rig) (f : Profile) (c : Arc) (S : Reinforced.Material) (q : ℝ)
    {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (w u : Fin 4 → ℝ) :
    area (shock r.D) (pairedRate r f c S q w u) (Control.unit (slab 0 T (tracking r c L))) =
      2*T*(gasFactor r w u * upperWeighted f c + lowerFactor r c w u * lowerWeighted f c +
        c.R*(liquidFactor r w u + solidFactor r q w u)) := by
  rw [flat_mask _ _ hL,moving_cross_section c _ _ hT
    (continuous_const.mul f.smooth.continuous) (continuous_const.mul f.smooth.continuous)
    continuousOn_const continuousOn_const (paired_rate r f c S q w u),const_weight]
  ring

def observeFront (h : Legal z) (q : ℝ) (w u : Fin 4 → ℝ) :=
  let r := rig h
  let f := vortex h
  let c := vessel h.2.2.2
  let S := material r (coefficient z)
  area (shock r.D) (pairedRate r f c S q w u)
    (Control.unit (slab 0 z.duration (tracking r c z.length)))

theorem app_phases (q : ℝ) (w u : Fin 4 → ℝ) :
    let r := rig h
    let f := vortex h
    let c := vessel h.2.2.2
    let g := gasState r
    let m := r.material false
    let T := (z.duration:ℝ)
    let A := 2*T*c.R
    let H := 2*T*g.heat r.o.d
    let W := 2*T*isentropic g r.o.d
    let shift := 2*T*Rim.gap c*g.v r.o.d*lowerWeighted f c
    observeFront h q w u =
      w 0 * (H*upperWeighted f c) + w 1 * (H*lowerWeighted f c) +
      w 2 * (A*m.heat r.o.d) + w 3 * (A*q) +
      u 0 * (W*upperWeighted f c) + u 1 * (W*lowerWeighted f c - shift) +
      u 2 * (A*isentropic m r.o.d) + u 3 * (A*(m.input r.o.d-q)) := by
  intro r f c g m T A H W shift
  refine (phase_integral r f c (material r (coefficient z)) q (length_pos h)
    (duration_pos h) w u).trans ?_
  unfold H W shift g m A T gasFactor lowerFactor liquidFactor solidFactor
  rw [gas_heat,gas_isentropic,gas_acceleration,(r.fits false).heat,
    ←work_isentropic _ r.o.rise.le,Rail.work_split,Rail.stress_power,Offset.workFactor]
  ring

theorem phase_totals (q : ℝ) :
    observeFront h q 1 0 = (read h q).front ∧ observeFront h q 0 1 = (read h q).work := by
  rw [app_ledger,app_phases,app_phases]
  simp only [Pi.one_apply,Pi.zero_apply,analytic,weights]
  constructor <;> ring

theorem phase_change (p q : ℝ) (w u : Fin 4 → ℝ) :
    observeFront h q w u - observeFront h p w u =
      (w 3 - u 3)*(2*(z.duration:ℝ)*z.radius)*(q-p) := by
  rw [app_phases,app_phases]
  simp only [Rail.AppMaterial.vessel]
  ring

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.phase_integral
#print axioms Kasumi.Impact.Atlas.TrackingLens.app_phases
#print axioms Kasumi.Impact.Atlas.TrackingLens.phase_totals
#print axioms Kasumi.Impact.Atlas.TrackingLens.phase_change
