import ImpactDiffuseFrontPatch
import ImpactDiffuseFrontHistory

/-!
Localized ambiguity on a travelling front. Even a protocol combining adaptive signed
calorimetric windows with arbitrary germ queries cannot identify all lateral band totals.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Calorimetry Observation

variable {D : Regime} (P : Protocol (experiment D)) {V : Set Plane}

def Family (V : Set Plane) (a b : ℝ) :=
  ∃ (H : Plane → ℝ) (d : ℝ), Observation.Probe V H ∧ 0 < d ∧
    ∀ x : ℝ, |x| < d →
      Accounting D (vary (energy D) H x) ∧
      (∀ p ∉ V, vary (energy D) H x =ᶠ[𝓝 p] (energy D)) ∧
      logbook P (vary (energy D) H x) = logbook P (energy D) ∧
      Split D a b x (vary (energy D) H x)

theorem invisible (hv : IsOpen V) (a b : ℝ) (ha : a < b)
    (hm : ¬ accessible P (differential D a b) V) :
    Family P V a b := by
  obtain ⟨H,hh,ht⟩ := localized_direction P _ hv hm
  obtain ⟨d,hd,he⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨H,d,hh,hd,fun x hx => ?_⟩
  obtain ⟨ho,hl,hs⟩ := he (show x ∈ Metric.ball (0:ℝ) d by
    rwa [Metric.mem_ball,Real.dist_eq,sub_zero])
  exact ⟨accounting ho,unaltered D hh x,hl,reallocation a b ho ha hs⟩

theorem point_survey (a b : ℝ) (ha : a < b) (hp : windows P = []) :
    Family P univ a b :=
  invisible P isOpen_univ a b ha (fun h => inspections P a b ha hp ((unrestricted P _).mp h))

theorem finite_survey {n : ℕ} (a b : Fin n → ℝ) (hw : ∀ j, a j < b j)
    (hd : Pairwise (fun j k => Disjoint (Icc (a j) (b j)) (Icc (a k) (b k))))
    (hk : (windows P).length < n) :
    ∃ j, Family P univ (a j) (b j) := by
  obtain ⟨j,hj⟩ := missed_band P a b hw hd hk
  exact ⟨j,invisible P isOpen_univ _ _ (hw j) (fun h => hj ((unrestricted P _).mp h))⟩

theorem every_neighborhood (hv : IsOpen V) (y ε : ℝ) (hy : hiddenState D y ∈ V) (hε : 0 < ε) :
    ∃ a b : ℝ, y < a ∧ a < b ∧ b < y+ε ∧ arc D a b ⊆ V ∧ Family P V a b := by
  obtain ⟨a,b,h₁,h₂,h₃,h₄,hm⟩ := nearby P hv y ε hy hε
  exact ⟨a,b,h₁,h₂,h₃,h₄,invisible P hv _ _ h₂ hm⟩

theorem estimation_limit (a b : ℝ) (h : Family P V a b) :
    ∃ r : ℝ, 0 < r ∧ ∀ estimate : List Answer → ℝ, ∃ G,
      Accounting D G ∧ logbook P G = logbook P (energy D) ∧
      (∀ p ∉ V, G =ᶠ[𝓝 p] (energy D)) ∧
      r ≤ |estimate (logbook P G) - Calorimetry.shock (experiment D) G (sensor D a b).φ| := by
  obtain ⟨H,d,_,hd,hh⟩ := h
  have hp := half_pos hd
  have hu := half_lt_self hd
  refine ⟨d/2,hp,fun f => ?_⟩
  rcases le_total (f (logbook P (energy D))) (D.heating*(b-a)) with hc|hc
  · obtain ⟨he,hg,hl,_,_,hr⟩ := hh (d/2) (by rwa [abs_of_pos hp])
    refine ⟨_,he,hl,hg,?_⟩
    rw [hl,hr]
    refine le_trans ?_ (neg_le_abs _)
    linarith only [hc]
  obtain ⟨he,hg,hl,_,_,hr⟩ := hh (-(d/2)) (by rwa [abs_neg,abs_of_pos hp])
  refine ⟨_,he,hl,hg,?_⟩
  rw [hl,hr]
  refine le_trans ?_ (le_abs_self _)
  linarith only [hc]

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.invisible
#print axioms Kasumi.Impact.Atlas.DiffuseFront.point_survey
#print axioms Kasumi.Impact.Atlas.DiffuseFront.finite_survey
#print axioms Kasumi.Impact.Atlas.DiffuseFront.every_neighborhood
#print axioms Kasumi.Impact.Atlas.DiffuseFront.estimation_limit
