import ImpactTrackingLensBoundary
import ImpactTrackingLensEntropy

/-! The nine-entry analytical ledger for the arc evaluator. Each constituent face or source is integrated from the coupled fields. The exterior is the independently evaluated sum of axial and transverse currents. -/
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


def analytic (h : Legal z) (q : ℝ) : Balance.Ledger :=
  let r := rig h
  let f := vortex h
  let c := vessel h.2.2.2
  let T := (z.duration:ℝ)
  let L := (z.length:ℝ)
  let A := 2*T*c.R
  let g := gasState r
  let m := r.material false
  let B := 2*L*c.R*(Rail.density r false + Rail.density r true)
  let shift := 2*T*Rim.gap c*g.v r.o.d*lowerWeighted f c
  { first := initialEnergy r c L
    last := 2*L*(sectionEnergy r c false + sectionEnergy r c true)
    exterior := exteriorFlow r f c L T
    work := 2*T*isentropic g r.o.d * weighted f c - shift +
      A*isentropic m r.o.d + A*(m.input r.o.d-q)
    front := 2*T*g.heat r.o.d * weighted f c + A*m.heat r.o.d + A*q
    drag := B*r.d.W^2*(1-Real.exp (-2*T))
    fluid := B*r.d.α^2*r.d.ν*T/3
    solid := B*r.d.α^2*(r.d.ν-r.d.k*T/2)*T*7/3
    slip := B*r.d.ν*r.d.α*r.d.V*T }

theorem app_ledger (q : ℝ) : read h q = analytic h q := by
  obtain ⟨h₁,h₂⟩ := app_endpoints h q
  have hx := (app_boundary h q).2.2.2.2.2.2
  have hs := app_shear h q
  rw [amount_eq] at hs
  change Balance.Ledger.mk (read h q).first (read h q).last (read h q).exterior
    (read h q).work (read h q).front (read h q).drag
    (read h q).fluid (read h q).solid (read h q).slip = _
  rw [analytic,Balance.Ledger.mk.injEq]
  exact ⟨h₁,h₂,hx,(app_work h q).1,app_front h q,hs⟩

theorem analytic_signal (hq : q ∈ Ioo 0 (cap (rig h))) (g : Lens) :
    signal h q g = matrixRead g (vessel h.2.2.2) (analytic h q) := by
  rw [← app_ledger h q]
  exact app_response h hq g

theorem analytic_affine (u q : ℝ) :
    analytic h q = Rail.Stability.swap (analytic h u) ((q-u)*(2*(z.duration:ℝ)*z.radius)) := by
  rw [analytic,analytic,Rail.Stability.swap,Balance.Ledger.mk.injEq]
  simp only [Rail.AppMaterial.vessel]
  repeat' constructor
  all_goals ring

theorem analytic_closed (hq : q ∈ Ioo 0 (cap (rig h))) : Balance.Closed (analytic h q) := by
  rw [←app_ledger]
  exact app_closed h hq

theorem analytic_balance (q : ℝ) :
    let d := analytic h q
    d.last = d.first ∧ d.exterior = d.work + Control.total d := by
  let u := rate h
  have hm : (analytic h u).last = (analytic h u).first := by
    rw [←app_ledger]
    exact app_storage _ _
  have he := (analytic_closed h (rate_mem h)).1
  change (analytic h u).last - (analytic h u).first + (analytic h u).exterior -
    (analytic h u).work = Control.total (analytic h u) at he
  rw [hm,sub_self,zero_add] at he
  rw [analytic_affine h u q]
  simp only [Rail.Stability.swap,Control.total]
  unfold Control.total at he
  exact ⟨hm,by linarith only [he]⟩

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.app_ledger
#print axioms Kasumi.Impact.Atlas.TrackingLens.analytic_signal
#print axioms Kasumi.Impact.Atlas.TrackingLens.analytic_affine
#print axioms Kasumi.Impact.Atlas.TrackingLens.analytic_closed
#print axioms Kasumi.Impact.Atlas.TrackingLens.analytic_balance
