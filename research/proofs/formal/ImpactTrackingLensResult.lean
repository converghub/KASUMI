import ImpactTrackingLensSolution

/-! Application theorem for the travelling cylindrical family. The same realized material generates all five channels, the physical lab-frame boundary readings, both entropy reports and every lens response. -/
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


open Rail.Stability (curved)

def Result (h : Legal z) (q : ℝ) : Prop :=
  let r := rig h
  let f := vortex h
  let c := vessel h.2.2.2
  let S := material r (coefficient z)
  let m := experiment r f c S
  let L := (z.length:ℝ)
  let T := (z.duration:ℝ)
  let ws := tracking r c L
  let A := slab 0 T ws
  let d := analytic h q
  (∀ x : X, x 2 = -1/2 → Rail.Observable r f x z.mach z.shockMach z.curl) ∧
  Rim.Sample r c ws 0 T ∧
  (∃ v : Models r, heat v = q ∧ FieldLaw r f c S v ∧
    (z.certified = true → Rail.Window.Valid r f c S (coefficient z) v)) ∧
  (∀ i k, net m (Flow.flux i k) A (fun _ => 1) =
    account (Flow.source i k) (Flow.rhs (curved r f c q) i k) m (Control.unit A)) ∧
  net m (Flow.summed .mass) A (fun _ => 1) = 0 ∧
  (∀ k, net m (Flow.summed (.impulse k)) A (fun _ => 1) =
    if k = 1 then 4*L*c.R*T*Rim.gap c else 0) ∧
  net m (Flow.summed .energy) A (fun _ => 1) = 0 ∧
  (∀ i, EntropyReport r f c S i L T) ∧
  read h q = d ∧ (∀ g, signal h q g = matrixRead g c d) ∧
  d.last = d.first ∧ Balance.Closed d ∧
  0 < d.front ∧ 0 < d.drag ∧ 0 < d.fluid ∧ 0 < d.solid ∧ 0 < d.slip

theorem app_result (hq : q ∈ Ioo 0 (cap (rig h))) :
    Result h q := by
  obtain ⟨v,rfl⟩ := realizes h hq
  let r := rig h
  let f := vortex h
  let c := vessel h.2.2.2
  have hp := Rail.AppMaterial.packet r (coefficient z) f c
  obtain ⟨hl,he,hn,hb⟩ := field_report hp rfl v (length_pos h) (duration_pos h) (duration_le h)
  obtain ⟨hm,hi,hc⟩ := app_capillary h
  refine ⟨fun _ => Rail.AppMaterial.observation h,Rail.AppMaterial.moving_sample h,
    ⟨v,rfl,hl,?_⟩,hn,hm,hi,hc,he,app_ledger h _,analytic_signal h hq,(analytic_balance h _).1,?_⟩
  · intro hz
    have hw : Reinforced.weight r ≤ ((coefficient z):ℝ) := by
      rw [coefficient,if_pos hz,(Rail.AppMaterial.design_spec h).1]
    have hs : Rail.criticalSlip r ≤ r.d.V := (Rim.second_law_iff r f c).mp
      (Rim.perfect_second_law r f c ((Rail.perfect_slip_iff r).mpr rfl))
    exact Rail.Window.valid f c (Rail.Window.direct hw) hs v
  rw [← app_ledger]
  exact hb

theorem requested : Result h (rate h) := app_result h (rate_mem h)

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.app_result
#print axioms Kasumi.Impact.Atlas.TrackingLens.requested
