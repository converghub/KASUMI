import ImpactArcObserverSources

/-! Competition between a strict material constraint and closed noisy scalar constraints. In an exact tie the strict constraint must be retained. The two directions use the same selection lemma. -/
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

theorem select_bound {l : ℝ} {n : ℕ} (hn : 1 ≤ n) (hz : Z.Finite)
    (g : ℝ → ℝ) (k : Report (scene f c h v) → ℝ)
    (hm : ∃ T ⊆ A, T.ncard ≤ n ∧ ∀ q ∈ rates v T, l < g q)
    (hk : ∀ z ∈ active f c h v Z, ∀ q ∈ strip f c h v ε z, k z ≤ g q) :
    ∃ T ⊆ A, ∃ Y ⊆ Z, T.ncard + Y.ncard ≤ n ∧
      ∀ q ∈ compatibleRates f c h v ε T Y, l < g q ∧
        ∀ z ∈ active f c h v Z, k z ≤ g q := by
  by_cases h₀ : ∃ z ∈ active f c h v Z, l < k z
  · obtain ⟨x,hx,hx'⟩ := h₀
    obtain ⟨z,hz',hu⟩ := max_on k (active_finite f c h v hz) ⟨x,hx⟩
    refine ⟨∅,empty_subset A,{z},singleton_subset_iff.mpr hz'.1,
      by simpa only [ncard_empty,ncard_singleton,zero_add],fun q hq => ?_⟩
    have he := hk z hz' q (hq.2 z rfl)
    exact ⟨hx'.trans_le ((hu x hx).trans he),fun y hy => (hu y hy).trans he⟩
  push_neg at h₀
  obtain ⟨T,ht,hc,hb⟩ := hm
  exact ⟨T,ht,∅,empty_subset Z,by simpa only [ncard_empty,add_zero],fun q hq =>
    ⟨hb q hq.1,fun y hy => (h₀ y hy).trans (hb q hq.1).le⟩⟩

theorem select_lower {l : ℝ} (hz : Z.Finite)
    (hm : ∃ T ⊆ A, T.ncard ≤ 3 ∧ ∀ q ∈ rates v T, l < q) :
    ∃ T ⊆ A, ∃ Y ⊆ Z, T.ncard + Y.ncard ≤ 3 ∧
      ∀ q ∈ compatibleRates f c h v ε T Y, l < q ∧
        ∀ z ∈ active f c h v Z, low f c h v ε z ≤ q := by
  apply select_bound f c h v (by decide) hz id _ hm
  intro z hz q hq
  rw [strip_interval f c h v hz] at hq
  exact hq.1

theorem select_upper {u : ℝ} (hz : Z.Finite)
    (hm : ∃ U ⊆ A, U.ncard ≤ 1 ∧ ∀ q ∈ rates v U, q < u) :
    ∃ T ⊆ A, ∃ Y ⊆ Z, T.ncard + Y.ncard ≤ 1 ∧
      ∀ q ∈ compatibleRates f c h v ε T Y, q < u ∧
        ∀ z ∈ active f c h v Z, q ≤ high f c h v ε z := by
  have hh : ∃ U ⊆ A, U.ncard ≤ 1 ∧ ∀ q ∈ rates v U, -u < -q := by
    simpa only [neg_lt_neg_iff]
  have hs := select_bound f c h v (ε := ε) le_rfl hz (fun q => -q)
    (fun z => -high f c h v ε z) hh
  have ht : ∀ z ∈ active f c h v Z, ∀ q ∈ strip f c h v ε z, -high f c h v ε z ≤ -q := by
    intro z hz q hq
    rw [strip_interval f c h v hz] at hq
    exact neg_le_neg hq.2
  simpa only [neg_lt_neg_iff,neg_le_neg_iff] using hs ht

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.select_bound
#print axioms Kasumi.Impact.Atlas.ArcObserver.select_lower
#print axioms Kasumi.Impact.Atlas.ArcObserver.select_upper
