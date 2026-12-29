import ImpactPopulationMatrix

/-! A constructive local ambiguity for the same physical experiment. Every sufficiently small signed change has a compatible shock assignment. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {I : Type} [Fintype I] {E : Experiment I} {G H : Plane → ℝ}

variable (P : Protocol E) (s : Gauge E)

theorem inferred (h : solvable P s) (hg : observable E G) (he : logbook P G = logbook P E.F) :
    display s G = display s E.F := by
  have hz := (data_equiv P s hg).mp he
  have hv : Observation.change (panel P s) positive (G-E.F) ∈
      attainable (panel P s) E.t cone positive (coverage P) E.F :=
    ⟨G,⟨hg.1.stable,hz.2⟩,fun _ => hg.2 _,rfl⟩
  have ha := necessary _ positive_open E.energy hv
  obtain ⟨c,hc⟩ := h
  have hn := formula _ _ _ ha hc
  change display (selectGauge P s none) G = _
  rw [response_formula P s hg,hn]
  simp [hz.1,selectGauge]

theorem direction (h : ¬solvable P s) :
    ∃ H : Plane → ℝ, ∃ u : ℝ, u ≠ 0 ∧
      ∀ᶠ a in 𝓝 (0:ℝ), observable E (vary E.F H a) ∧
        logbook P (vary E.F H a) = logbook P E.F ∧
        display s (vary E.F H a) = display s E.F - a*u := by
  haveI := panel_finite P s
  obtain ⟨v,hv,hx,hu⟩ := missed (panel P s) (contrast P none) (matrix P)
    (hidden_open positive_open) h
  obtain ⟨H,hH,hv'⟩ := (synthesize _ (hidden_open positive_open)).mp hv
  have hp : Observation.Probe (Observation.hidden positive E.S) H :=
    ⟨hH.1,hH.2.1,hH.2.2.trans fun _ hx =>
      ⟨hx.1,fun hs => hx.2 (closure_mono subset_union_left hs)⟩⟩
  refine ⟨H,_,hu,?_⟩
  filter_upwards [compact_effect E hp,alternatives cone_open E.energy hH] with a ha hc
  refine ⟨ha,(data_equiv P s ha).mpr ⟨?_,hc.traces⟩,?_⟩
  · intro j
    rw [probe_change _ E.F hH,hv',dotProduct_smul,hx,smul_zero]
  · change display (selectGauge P s none) _ = _
    rw [response_formula P s ha,probe_change _ E.F hH,hv',dotProduct_smul,smul_eq_mul]
    rfl

theorem ambiguity (h : ¬solvable P s) :
    ∀ᶠ b : ℝ in 𝓝 0, ∃ G, observable E G ∧ logbook P G = logbook P E.F ∧
      display s G = display s E.F + b := by
  obtain ⟨H,u,hu,he⟩ := direction P s h
  have ht : Tendsto (fun b : ℝ => -b/u) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 (0:ℝ))).neg.div_const u
  filter_upwards [ht.eventually he] with b hb
  exact ⟨_,hb.1,hb.2.1,hb.2.2.trans (by rw [div_mul_cancel₀ _ hu,sub_neg_eq_add])⟩

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.inferred
#print axioms Kasumi.Impact.Atlas.Calorimetry.direction
#print axioms Kasumi.Impact.Atlas.Calorimetry.ambiguity
