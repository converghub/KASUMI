import ImpactArcObserverEquality

/-! A complete classification for any terminating adaptive branch. If one informative signed exposure occurs, a single recorded scalar with known gain suffices. -/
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

def saved (j : Calorimetry.Index P) := gain f c h v ((windows P).get j)

theorem certificate_iff (a : Calorimetry.Index P → ℝ) :
    Observation.Balanced (panel P s) (discrepancy P a) (unresolved P) ↔
      hidden r ∈ probes P ∨ gain f c h v s = ∑ j, a j * saved f c h v P j := by
  rw [balanced_iff f c h v P s,discrepancy,residual_eval,sub_eq_zero]
  simp only [Calorimetry.matrix,contrast_mass f c h v P s]
  rfl

def informative :=
  hidden r ∈ probes P ∨ ∃ u ∈ windows P, gain f c h v u ≠ 0

theorem picked (j : Calorimetry.Index P) (hj : saved f c h v P j ≠ 0) :
    Observation.Balanced (panel P s)
      (discrepancy P (Pi.single j (gain f c h v s / saved f c h v P j))) (unresolved P) := by
  apply (certificate_iff f c h v P s _).mpr
  right
  simp [Pi.single_apply,ite_mul,div_mul_cancel₀ _ hj]

theorem decide_branch :
    solvable P s ↔ gain f c h v s = 0 ∨ informative f c h v P := by
  constructor
  · rintro ⟨a,hb⟩
    rcases (certificate_iff f c h v P s a).mp hb with he|he
    · exact .inr (.inl he)
    by_cases ht : ∃ u ∈ windows P, gain f c h v u ≠ 0
    · exact .inr (.inr ht)
    push_neg at ht
    exact .inl (he.trans (Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right (a j)
      (ht _ (List.get_mem _ _))))
  rintro (he|he|⟨u,hu,hn⟩)
  · exact ⟨0,(certificate_iff f c h v P s _).mpr (.inr (by simp [he]))⟩
  · exact ⟨0,(certificate_iff f c h v P s _).mpr (.inl he)⟩
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hu
  exact ⟨_,picked f c h v P s j hn⟩

theorem decidable_record :
    (∀ G, observable (scene f c h v) G → logbook P G = logbook P v.F →
      display s G = display s v.F) ↔ gain f c h v s = 0 ∨ informative f c h v P :=
  (identifiable P s).trans (decide_branch f c h v P s)

theorem unrecoverable (hs : gain f c h v s ≠ 0) (hp : ¬ informative f c h v P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo (-δ) δ, ∃ m : Models r,
      logbook P m.F = logbook P v.F ∧ display s m.F = display s v.F + t ∧
      Flow.CoupledLaw (experiment r f c S) (curved r f c (Rail.Stability.heat m))
        (Rim.domain r c) ∧
      Flow.Distribution (experiment r f c S) (curved r f c (Rail.Stability.heat m))
        (Rim.domain r c) := by
  obtain ⟨δ,hδ,hd⟩ := common_record P s (fun he =>
    ((decide_branch f c h v P s).mp he).elim hs hp)
  refine ⟨δ,hδ,fun t ht => ?_⟩
  obtain ⟨G,hg,he,ho,hc,hD,_⟩ := hd t ht
  obtain ⟨m,rfl,hm⟩ := (matches_loads f c h v G).mp ho
  rw [hm] at hc hD
  exact ⟨m,hg,he,hc,hD⟩

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.certificate_iff
#print axioms Kasumi.Impact.Atlas.ArcObserver.picked
#print axioms Kasumi.Impact.Atlas.ArcObserver.decide_branch
#print axioms Kasumi.Impact.Atlas.ArcObserver.decidable_record
#print axioms Kasumi.Impact.Atlas.ArcObserver.unrecoverable
