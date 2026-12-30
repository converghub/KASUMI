import ImpactArcObserverAllMach
import ImpactEnvelopeFour

/-! The complete record of a terminating observer. Once the thermal rate is fixed so is the full constitutive load field on this experiment. Otherwise the remaining uncertainty is exactly the spectrum of the inspected material germs. -/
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

def points : Set Plane := {x | x ∈ probes P}

def rates (v : Models r) (A : Set Plane) :=
  {q | ∃ m : Models r, Envelope.Fits v.F m.F A ∧ Rail.Stability.heat m = q}

def possible := {q | ∃ m : Models r, logbook P m.F = logbook P v.F ∧ Rail.Stability.heat m = q}

theorem same_stations (m : Models r) : Envelope.Fits v.F m.F (stations r) := by
  rintro _ ⟨j,rfl⟩
  cases j
  · exact m.match_pair.1.trans v.match_pair.1.symm
  exact m.match_pair.2.trans v.match_pair.2.symm

theorem rates_eq (A : Set Plane) :
    rates v A = price r '' Spectrum (hidden r) v.F (stations r ∪ A) := by
  ext q
  constructor
  · rintro ⟨m,hm,rfl⟩
    exact ⟨m.F (hidden r),⟨m.F,m.stable,fun y hy => hy.elim (same_stations v m y)
      (hm y),rfl⟩,from_energy m⟩
  rintro ⟨_,⟨G,hG,hg,rfl⟩,rfl⟩
  let m : Models r := ⟨G,hG,(hg _ (.inl (visible r false))).trans v.match_pair.1,
    (hg _ (.inl (visible r true))).trans v.match_pair.2⟩
  exact ⟨m,fun y hy => hg _ (.inr hy),(from_energy m).symm⟩

theorem blind_record (hp : ¬ informative f c h v P) (m : Models r) :
    logbook P m.F = logbook P v.F ↔ Envelope.Fits v.F m.F (points f c h v P) := by
  have he : logbook P m.F = logbook P v.F ↔
      (∀ u ∈ windows P, display u m.F = display u v.F) ∧
      ∀ x ∈ probes P, m.F =ᶠ[𝓝 x] v.F := replies_match P _
  rw [he]
  refine and_iff_right ?_
  intro u hu
  have hn : gain f c h v u = 0 := by
    by_contra he
    exact hp (.inr ⟨u,hu,he⟩)
  rw [scalar,scalar,(aperture_zero f c h v u).mp hn,zero_mul,zero_mul]

theorem blind_possible (hp : ¬ informative f c h v P) :
    possible f c h v P = rates v (points f c h v P) := by
  ext q
  simp only [possible,rates,mem_setOf_eq,blind_record f c h v P hp]

theorem determined_record (hp : informative f c h v P) (m : Models r)
    (hm : logbook P m.F = logbook P v.F) :
    Rail.Stability.heat m = Rail.Stability.heat v := by
  obtain ⟨hw,hp'⟩ := (replies_match P m.F).mp hm
  rcases hp with he|⟨u,hu,hn⟩
  · exact (same_hidden m v).mpr (hp' _ he).eq_of_nhds
  rw [←from_window f c h v u hn m,←from_window f c h v u hn v,hw u hu]
  rfl

theorem determined_possible (hp : informative f c h v P) :
    possible f c h v P = {Rail.Stability.heat v} := by
  ext q
  constructor
  · rintro ⟨m,hm,rfl⟩
    exact determined_record f c h v P hp m hm
  intro hq
  exact ⟨v,rfl,hq.symm⟩

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.same_stations
#print axioms Kasumi.Impact.Atlas.ArcObserver.rates_eq
#print axioms Kasumi.Impact.Atlas.ArcObserver.blind_record
#print axioms Kasumi.Impact.Atlas.ArcObserver.blind_possible
#print axioms Kasumi.Impact.Atlas.ArcObserver.determined_record
#print axioms Kasumi.Impact.Atlas.ArcObserver.determined_possible
