import ImpactArcObserverContinuation

/-! Unconditional realization and optimality of the four-germ threshold for this family. The quantifiers concern preserving the entire conditional set with a subset of the original settings. They do not impose four probes on a freely redesigned experiment. -/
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

variable {V : Set Plane}

def robust_branch (V : Set Plane) (a : ℝ) (m : Models r) :=
  Sharp v (points f c h v P) V a m ∧
  logbook P m.F = logbook P v.F ∧
  (∀ u : Gauge (scene f c h v), display u m.F = display u v.F) ∧
  worlds f c h v m (extend (sample _ (quartet (hidden r) a)) P) = band v a ∧
  ∀ Q : Protocol (scene f c h v),
    examined f c h v m Q ⊆ stations r ∪ points f c h v P ∪ targets (hidden r) a →
    ((worlds f c h v m (extend Q P) = band v a ↔
      silent f c h v m Q ∧ targets (hidden r) a ⊆ examined f c h v m Q) ∧
    (worlds f c h v m (extend Q P) = band v a → 4 ≤ (inspections m.F Q).length) ∧
    (silent f c h v m Q → ∀ i ∈ Four.probes,
      probeAt (hidden r) a i ∉ examined f c h v m Q →
      excursion v a i ∈ worlds f c h v m (extend Q P) \ band v a))

theorem optimal (hp : ¬ informative f c h v P) (hs : points f c h v P ⊆ positive)
    (hV : V ∈ 𝓝 (hidden r)) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ m : Models r, robust_branch f c h v P V a m := by
  filter_upwards [local_sharpness v (finite_points f c h v P).isCompact hs
    (fun h => hp (.inl h)) hV] with a ha
  obtain ⟨m,H⟩ := ha
  refine ⟨m,H,prior f c h v P m hp H,fun u => ?_,four_sampled f c h v P m hp H,
    fun Q hb => ⟨continued_criterion f c h v P m Q hp H hb,
      minimum_inspections f c h v P m Q hp H hb,
      fun hq _ hi => missing_candidate f c h v P m Q hp H hb hq hi⟩⟩
  rw [scalar,scalar,H.same]

theorem initial (hV : V ∈ 𝓝 (hidden r)) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ m : Models r,
      robust_branch f c h v .stop V a m := by
  exact optimal f c h v .stop (by simp [informative,probes,windows])
    (by simp [points,probes]) hV

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.optimal
#print axioms Kasumi.Impact.Atlas.ArcObserver.initial
