import ImpactArcObserverRoute

/-! Exact continuation after a blind but otherwise arbitrary adaptive history. Earlier inspections, including repeats, remain constraints. Any subsequent nonzero signed gain fixes the heat rate outright. -/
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

variable (m : Models r) (Q : Protocol (scene f c h v)) {V : Set Plane} {a : ℝ}

def worlds := {q | ∃ n : Models r,
  logbook Q n.F = logbook Q m.F ∧ Rail.Stability.heat n = q}
def examined := sites (inspections m.F Q)
def silent := ∀ u ∈ panels m.F Q, gain f c h v u = 0

theorem silent_reply (hs : silent f c h v m Q) (n : Models r) :
    logbook Q n.F = logbook Q m.F ↔ Envelope.Fits m.F n.F (examined f c h v m Q) := by
  rw [route]
  refine and_iff_right ?_
  intro u hu
  rw [scalar,scalar,(aperture_zero f c h v u).mp (hs u hu),zero_mul,zero_mul]

theorem active_reply (hs : ¬ silent f c h v m Q) (n : Models r)
    (hn : logbook Q n.F = logbook Q m.F) : Rail.Stability.heat n = Rail.Stability.heat m := by
  unfold silent at hs
  push_neg at hs
  obtain ⟨s,hs,hg⟩ := hs
  rw [←from_window f c h v s hg,←from_window f c h v s hg,((route Q m.F n.F).mp hn).1 s hs]

theorem continued_active (hs : ¬ silent f c h v m Q) :
    worlds f c h v m (extend Q P) = {Rail.Stability.heat m} := by
  ext q
  constructor
  · rintro ⟨n,hn,rfl⟩
    exact active_reply f c h v m Q hs n ((extend_log P Q m.F n.F).mp hn).2
  exact fun hq => ⟨m,rfl,hq.symm⟩

theorem continued_rates (hp : ¬ informative f c h v P)
    (hm : logbook P m.F = logbook P v.F) (hs : silent f c h v m Q) :
    worlds f c h v m (extend Q P) =
      rates m (points f c h v P ∪ examined f c h v m Q) := by
  have he := (blind_record f c h v P hp m).mp hm
  have hh (n : Models r) : logbook (extend Q P) n.F = logbook (extend Q P) m.F ↔
      Envelope.Fits m.F n.F (points f c h v P ∪ examined f c h v m Q) := by
    rw [extend_log,hm,blind_record f c h v P hp,silent_reply f c h v m Q hs]
    constructor
    · rintro ⟨h₁,h₂⟩ x (hx|hx)
      · exact (h₁ _ hx).trans (he _ hx).symm
      exact h₂ _ hx
    intro hr
    exact ⟨fun x hx => (hr _ (.inl hx)).trans (he _ hx),fun x hx => hr _ (.inr hx)⟩
  ext q
  simp only [worlds,rates,mem_setOf_eq,hh]

theorem continued_sample (hp : ¬ informative f c h v P)
    (hm : logbook P m.F = logbook P v.F) (xs : List Plane) :
    worlds f c h v m (extend (sample _ xs) P) = rates m (points f c h v P ∪ sites xs) := by
  have he := sample_route (E := scene f c h v) m.F xs
  have hq : silent f c h v m (sample _ xs) := by simp [silent,he.2]
  rw [continued_rates f c h v P m _ hp hm hq,examined,he.1]

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.silent_reply
#print axioms Kasumi.Impact.Atlas.ArcObserver.active_reply
#print axioms Kasumi.Impact.Atlas.ArcObserver.continued_active
#print axioms Kasumi.Impact.Atlas.ArcObserver.continued_rates
#print axioms Kasumi.Impact.Atlas.ArcObserver.continued_sample
