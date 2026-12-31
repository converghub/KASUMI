import ImpactDiffuseFrontCertificate
import ImpactDiffuseFrontInterpolation

/-!
Exact pointwise criterion. Every uninspected mixed state admits smooth independent heating
changes even with both unsigned halves of every adaptive window held fixed.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Calorimetry

variable {D : Regime} (P : Protocol (experiment D)) {V : Set Plane}

def SameData (G : Plane → ℝ) :=
  logbook P G = logbook P (energy D) ∧
  ∀ s ∈ windows P, ∀ i, Calorimetry.shock (experiment D) G (s i).φ =
    Calorimetry.shock (experiment D) (energy D) (s i).φ

theorem independent_heat {n : ℕ} (Y : Fin n → ℝ) (hi : Function.Injective Y)
    (hv : IsOpen V) (hs : ∀ i, hiddenState D (Y i) ∈ V)
    (hp : ∀ i, hiddenState D (Y i) ∉ probes P) :
    ∀ᶠ u : Fin n → ℝ in 𝓝 0, ∃ G, Certified D G ∧ SameData P G ∧
      (∀ p ∉ V, G =ᶠ[𝓝 p] energy D) ∧
      ∀ i, frontHeat D G (Y i) = D.heating + u i ∧
        frontWork D G (Y i) = D.work - u i := by
  have hm (i) : (hiddenState D ∘ Y) i ∈ Observation.hidden positive (coverage P) ∩ V := by
    rw [coverage_gap]
    exact ⟨⟨unseen D (Y i),hp i⟩,hs i⟩
  have ht : Tendsto (fun u : Fin n → ℝ => fun i => -(u i)/D.m) (𝓝 0) (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hs' : Tendsto (fun u : Fin n → ℝ => u i) (𝓝 0) (𝓝 0) :=
      (continuous_apply i).continuousAt
    simpa using hs'.neg.div_const D.m
  have he := independent_states P _ hv ((hidden_injective D).comp hi) hm
  filter_upwards [ht.eventually he] with u hu
  obtain ⟨G,hG,hl,hv',hw,hh⟩ := hu
  refine ⟨G,certificate D G hG,⟨hl,hw⟩,hv',fun i => ?_⟩
  have hj : (G - energy D) (hiddenState D (Y i)) = -(u i)/D.m := hh i
  rw [frontHeat,frontWork,hj,mul_div_cancel₀ _ D.m_pos.ne',sub_neg_eq_add,sub_eq_add_neg]
  exact ⟨rfl,rfl⟩

theorem uninspected (y : ℝ) (hv : IsOpen V) (hs : hiddenState D y ∈ V)
    (hp : hiddenState D y ∉ probes P) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ G, Certified D G ∧ SameData P G ∧
      (∀ p ∉ V, G =ᶠ[𝓝 p] energy D) ∧
      frontHeat D G y = D.heating + t ∧ frontWork D G y = D.work - t := by
  have hi : Function.Injective (fun _ : Fin 1 => y) := fun _ _ _ => Subsingleton.elim _ _
  have ht : Tendsto (fun t : ℝ => fun _ : Fin 1 => t) (𝓝 0) (𝓝 0) :=
    tendsto_pi_nhds.mpr fun _ => tendsto_id
  filter_upwards [ht.eventually (independent_heat P _ hi hv (fun _ => hs) (fun _ => hp))]
    with t hu
  obtain ⟨G,hg,hl,hr,h⟩ := hu
  exact ⟨G,hg,hl,hr,h 0⟩

theorem point_iff (y : ℝ) :
    (∀ G, Certified D G → logbook P G = logbook P (energy D) →
      frontHeat D G y = D.heating) ↔ hiddenState D y ∈ probes P := by
  constructor
  · intro h
    by_contra hp
    obtain ⟨d,hd,he⟩ := Metric.mem_nhds_iff.mp (uninspected P y isOpen_univ (mem_univ _) hp)
    obtain ⟨G,hg,hl,_,ht,_⟩ := he (show d/2 ∈ Metric.ball (0:ℝ) d by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hd)]
      exact half_lt_self hd)
    exact (half_pos hd).ne' (add_eq_left.mp (ht.symm.trans (h G hg hl.1)))
  intro hp G _ he
  have h : G (hiddenState D y) = energy D (hiddenState D y) :=
    (((replies_match P G).mp he).2 _ hp).eq_of_nhds
  rw [frontHeat,Pi.sub_apply,h,sub_self,mul_zero,sub_zero]

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.independent_heat
#print axioms Kasumi.Impact.Atlas.DiffuseFront.uninspected
#print axioms Kasumi.Impact.Atlas.DiffuseFront.point_iff
