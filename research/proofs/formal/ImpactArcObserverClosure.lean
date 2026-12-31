import ImpactArcObserverClipped
import ImpactPopulationSup

/-! The posterior can be open, closed, half open or a singleton. Its closure is a compact interval. Treating the interval as closed is valid for worst absolute errors even when one or both endpoint laws do not exist. -/
noncomputable section
namespace Kasumi.Impact.Atlas.ArcObserver
open Coupled MeasureTheory Set Filter PhaseAffine
open scoped Topology

open Kasumi.Impact.Envelope
open Crossing (Profile)
open Curved (shock)
open Rail (Rig layers)
open Rail.Stability
open Rail.Window (MaterialConditions)
open Reinforced (Material)
open Calorimetry

variable {r : Rig} {w : ℝ} {S : Material}

open Rail.Window (boundary)
open Reinforced (experiment)
variable (f : Profile) (c : Rim.Arc) (h : MaterialConditions r w S) (v : Models r)

open Envelope.Observation (moment residual_eval)
variable (P : Protocol (scene f c h v)) (s : Gauge (scene f c h v))

variable (e : Stream) {ε q : ℝ} {A B : Set Plane}
variable {Z Y : Set (Report (scene f c h v))}

theorem connected_rates (ha : A.Finite) (hs : A ⊆ positive) : (rates v A).OrdConnected := by
  by_cases hp : hidden r ∈ A
  · rw [at_point v hp]
    exact ordConnected_singleton
  obtain ⟨y,_,x,_,d,_,hr⟩ := extrema v ha.isCompact hs hp
  rw [hr]
  exact ordConnected_Ioo

theorem connected_record (ha : A.Finite) (hs : A ⊆ positive) :
    (compatibleRates f c h v ε A Z).OrdConnected := by
  apply ordConnected_iff.mpr
  intro x hx y hy _ z hz
  apply filter_record f c h v ⟨x,hx⟩ ((connected_rates v ha hs).out hx.1 hy.1 hz)
  · intro k hk
    have h₁ := hx.2 k hk.1
    rw [strip_interval f c h v hk] at h₁
    exact h₁.1.trans hz.1
  intro k hk
  have h₂ := hy.2 k hk.1
  rw [strip_interval f c h v hk] at h₂
  exact hz.2.trans h₂.2

theorem contained_rates :
    feasibleRates f c h v P e ε ⊆ Ioo (0 : ℝ) (cap r) := by
  rintro _ ⟨m,_,_,_,rfl⟩
  exact (exact_choice (positive_solid r) _).mp ⟨m,rfl⟩

theorem closed_rates (he : bounded ε e) (hs : scanned f c h v P e ⊆ positive) :
    let W := feasibleRates f c h v P e ε
    sInf W ≤ sSup W ∧ closure W = Icc (sInf W) (sSup W) := by
  intro W
  have hW : W.Nonempty := ⟨_,nominal f c h v P e he⟩
  have hb : W ⊆ Ioo (0:ℝ) (cap r) := contained_rates f c h v P e
  have h₁ : BddBelow W := ⟨0,fun _ ht => (hb ht).1.le⟩
  have h₂ : BddAbove W := ⟨cap r,fun _ ht => (hb ht).2.le⟩
  have hc : W.OrdConnected := by
    unfold W
    rw [read_iff f c h v P e ((abs_nonneg _).trans (he 0))]
    exact connected_record f c h v (scanned_finite f c h v P e) hs
  have hx := (convex_iff_ordConnected.mpr hc).closure.ordConnected
  exact ⟨csInf_le_csSup h₁ h₂ hW,Set.Subset.antisymm
    (closure_minimal (fun _ ht => ⟨csInf_le h₁ ht,le_csSup h₂ ht⟩) isClosed_Icc)
    (hx.out (csInf_mem_closure hW h₁) (csSup_mem_closure hW h₂))⟩

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.connected_rates
#print axioms Kasumi.Impact.Atlas.ArcObserver.connected_record
#print axioms Kasumi.Impact.Atlas.ArcObserver.contained_rates
#print axioms Kasumi.Impact.Atlas.ArcObserver.closed_rates
