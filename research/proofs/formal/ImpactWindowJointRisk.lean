import ImpactWindowDual

/-! An exact conditional error criterion for signed sums of ledger readings, an actual transverse response, and the signed enclosure of three numerical errors. All candidates fit the same experimental dossier and adaptive survey output. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Window
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine Stability
open Crossing (Profile)
open Reinforced (Material Twin experiment twinBody mixedMargin)

open Reinforced (Accumulates Survey minimumResponse)
variable {r : Rig} {T : Set ℝ} {α : Type} {w ε : ℝ} {S : Material}
variable (plan : Dossier r T → Survey α)

open Film
variable {ι : Type*} [Fintype ι] (s : ι → Sensor r) (wt : ι → ℝ)
variable (f : Profile) (c : Rim.Arc) {x : X} (hx : x ∈ Rim.domain r c) (hy : 1 < x 2)
variable (i : Bool) (b : ℝ)

def centre := intercept s wt (common r (Reinforced.baseline r))

theorem aggregate_calibrated (h : Matches plan ε w S) (u : Models r) :
    aggregate s wt S u = coefficient s wt * Stability.heat u + centre s wt :=
  aggregate_eq s wt (from_twin h.1) u

def combinedValue (x : X) (S : Material) (v : Models r) :=
  aggregate s wt S v + b * Reinforced.response r f c S x i

include hx hy in
theorem physical_risk (hε : 0 < ε) (ht : criticalSlip r ≤ r.d.V)
    (A : Dossier r T → α → ℝ) (D u v z e : ℝ) {R U : ℝ} (hr : 0 ≤ R) (hu : 0 ≤ U) :
    (∀ w S, Matches plan ε w S → Complete r S w → ∀ l : Models r,
      ∀ j k n, CoupledErrors D R U j k n →
        |combinedValue s wt f c i b x S l + u*j + v*k + z*n -
          A (dossier T S l) (output plan S l)| ≤ e) ↔
      (b = 0 ∨ Accumulates T 0) ∧
      |coefficient s wt * (cap r/2) + centre s wt + b*minimumResponse r + u*D -
          A (referenceData r T) (standard plan)| +
        (|coefficient s wt| * (cap r/2) + Film.margin R U u v z) ≤ e := by
  rw [←dual_bound r T (coefficient s wt) b (centre s wt) D u v z _ e hr hu]
  constructor
  · intro H q hq L hL
    obtain ⟨w,S,h,hc,l,hl,hx'⟩ := (joint plan hε ht q L).mpr ⟨hq,hL⟩
    have hd := H w S h hc l
    rw [combinedValue,aggregate_calibrated plan s wt h l,hl,
      (hx' f c x hx hy i).1,(h.2.2 l).1,(h.2.2 l).2] at hd
    exact hd
  intro H w S h _ l
  have hL := (response_condition plan _ hε).mp ⟨w,S,h,rfl⟩
  rw [combinedValue,aggregate_calibrated plan s wt h l,Reinforced.response_eq h.1 f c hx hy i,
    (h.2.2 l).1,(h.2.2 l).2]
  exact H _ (heat_mem l) _ hL

end Kasumi.Impact.Atlas.Rail.Window
#print axioms Kasumi.Impact.Atlas.Rail.Window.aggregate_calibrated
#print axioms Kasumi.Impact.Atlas.Rail.Window.physical_risk
