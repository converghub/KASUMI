import ImpactArcObserverCertificate

/-! A sharp example with positive noise and all three types of constraint. The exact rate error radius is three quarters of the original half-width. The optimal point shifts by one quarter. These identities refer to a fixed realized transcript. -/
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

variable (f : Profile) (c : Rim.Arc) (h : MaterialConditions r w S)
variable (m : Models r) (s : Gauge (scene f c h m)) (a : ℝ)

def demanding :=
  let P := runThree f c h m s a
  let e := perturbation f c h m s a
  let ε := tolerance f c h m s a
  let W := feasibleRates f c h m P e ε
  0 < ε ∧ (∀ i, |e i| < ε) ∧ scanned f c h m P e ⊆ positive ∧
  W = clipped m a ∧
  (∀ x d : ℝ, (∀ q ∈ W, |x-q| ≤ d) ↔
    |x - (Rail.Stability.heat m - width r a / 4)| + 3/4 * width r a ≤ d) ∧
  (∀ T ⊆ scanned f c h m P e, ∀ Y ⊆ received f c h m P e,
    W = compatibleRates f c h m ε T Y → T.ncard = 3 ∧ Y.ncard = 1)

theorem demand {A V : Set Plane} {v : Models r} (H : Sharp v A V a m)
    (hg : gain f c h m s ≠ 0) : demanding f c h m s a := by
  obtain ⟨hε,he,_⟩ := calibrated f c h m s a H.small hg
  obtain ⟨hp,hy⟩ := ran_three f c h m s a H.small
  have hs := hp.le.trans (diff_subset.trans (H.near.trans inter_subset_right))
  have hw := mixed_observed f c h m s a H hg
  refine ⟨hε,he,hs,hw,fun x d => ?_,fun T ht Y hY hm => ?_⟩
  · refine (rate_maximum f c h m _ _ (fun i => (he i).le) hs x d).trans ?_
    rw [hw,clipped]
    have hh : Rail.Stability.heat m - width r a < Rail.Stability.heat m + width r a/2 := by
      linarith only [H.positiveWidth]
    rw [csInf_Ioc hh,csSup_Ioc hh]
    ring_nf
  obtain ⟨rfl,rfl⟩ := mixed_irredundant f c h m s a H hg
    (ht.trans hp.le) (hY.trans hy.le) (hm.symm.trans hw)
  exact ⟨count_three _ H.small,ncard_singleton _⟩

variable (v : Models r) {V : Set Plane} {T L : ℝ}

theorem physical_mixture (hV : V ∈ 𝓝 (hidden r)) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ m : Models r, Sharp v ∅ V a m ∧
      ∀ (T L : ℝ) (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) (hL : 0 < L),
        demanding f c h m (meter f c h m hT ht hL) a := by
  filter_upwards [local_sharpness v isCompact_empty (empty_subset _) (by simp) hV] with a ha
  obtain ⟨m,H⟩ := ha
  exact ⟨m,H,fun _ _ hT ht hL =>
    demand f c h m _ a H (nonzero f c h m hT ht hL).ne'⟩

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.demand
#print axioms Kasumi.Impact.Atlas.ArcObserver.physical_mixture
