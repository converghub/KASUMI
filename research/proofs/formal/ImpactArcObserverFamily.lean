import ImpactArcObserverExposure

/-! Characterize the complete family seen by the observation theorem. Every calibrated law is an actual stable thermal reconstruction and every reconstruction gives the same dynamics. -/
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

theorem integrable (s : Sensor (scene f c h v)) (G : Plane → ℝ) :
    Integrable G (recorded (scene f c h v) s.φ) := by
  rw [dirac f c h v]
  exact integrable_dirac.smul_measure ENNReal.ofReal_ne_top

theorem family (G : Plane → ℝ) : observable (scene f c h v) G ↔
    ∃ m : Models r, G = m.F := by
  constructor
  · rintro ⟨hg,_⟩
    refine ⟨⟨G,fun x hx => (hg.stable x hx).1,?_,?_⟩,rfl⟩
    · exact (hg.traces _ (visible r false)).trans v.match_pair.1
    exact (hg.traces _ (visible r true)).trans v.match_pair.2
  rintro ⟨m,rfl⟩
  refine ⟨⟨tight m,?_⟩,fun s => (integrable f c h v s _).integrableOn⟩
  rintro _ ⟨i,rfl⟩
  cases i
  · exact m.match_pair.1.trans v.match_pair.1.symm
  exact m.match_pair.2.trans v.match_pair.2.symm

theorem loss_change (m : Models r) :
    Rail.Stability.heat m = Rail.Stability.heat v -
      flux r * (m.F (hidden r) - v.F (hidden r)) := by
  have he : m.F (pairOf r).R = v.F (pairOf r).R :=
    (m.match_pair.2.trans v.match_pair.2.symm).eq_of_nhds
  change flux r * (m.F (pairOf r).R - m.F (hidden r)) =
    flux r * (v.F (pairOf r).R - v.F (hidden r)) - _
  rw [he]
  ring

theorem exact_loads (m : Models r) :
    Calorimetry.loads (scene f c h v) m.F = curved r f c (Rail.Stability.heat m) := by
  funext e i
  change alter (curved r f c (Rail.Stability.heat v)) (mark r) (m.F - v.F) e i = _
  by_cases hs : solidWave e
  · rw [alter,mark,if_pos hs,curved,replace,if_pos hs,curved,replace,if_pos hs,
      loss_change v m]
    have hx := (missing r).1
    simp only [debit,sole,abs_of_pos (positive_flux r),indicator_of_mem hx,Pi.sub_apply,
      Calorimetry.move,rate,Flow.physical,Flow.Rates.mk.injEq,true_and,and_true]
    constructor <;> ring
  simp only [alter,mark,if_neg hs,curved,replace,debit,inactive,abs_zero,zero_mul,Calorimetry.move,
    sub_zero,add_zero]

theorem matches_loads (G : Plane → ℝ) : observable (scene f c h v) G ↔
    ∃ m : Models r, G = m.F ∧ Calorimetry.loads (scene f c h v) G =
      curved r f c (Rail.Stability.heat m) := by
  rw [family]
  exact ⟨fun ⟨m,he⟩ => ⟨m,he,he.symm ▸ exact_loads f c h v m⟩,fun ⟨m,he,_⟩ => ⟨m,he⟩⟩

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.integrable
#print axioms Kasumi.Impact.Atlas.ArcObserver.family
#print axioms Kasumi.Impact.Atlas.ArcObserver.loss_change
#print axioms Kasumi.Impact.Atlas.ArcObserver.exact_loads
#print axioms Kasumi.Impact.Atlas.ArcObserver.matches_loads
