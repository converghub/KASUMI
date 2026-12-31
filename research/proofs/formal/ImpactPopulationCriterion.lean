import ImpactPopulationAmbiguity

/-! The same finite signed-measure cancellation characterises all decoders, including nonlinear and variable stopping rules. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {I : Type} [Fintype I] {E : Experiment I} {G H : Plane → ℝ}

variable (P : Protocol E) (s : Gauge E)

theorem identifiable :
    (∀ G, observable E G → logbook P G = logbook P E.F → display s G = display s E.F) ↔
      solvable P s := by
  refine ⟨fun h => ?_,fun h _ => inferred P s h⟩
  by_contra hn
  obtain ⟨d,hd,hs⟩ := Metric.mem_nhds_iff.mp (ambiguity P s hn)
  obtain ⟨G,hg,he,ht⟩ := hs (show d/2 ∈ Metric.ball (0:ℝ) d by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hd)]
    exact half_lt_self hd)
  exact (half_pos hd).ne' (add_eq_left.mp (ht.symm.trans (h G hg he)))

theorem common_record (hn : ¬solvable P s) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ Ioo (-d) d, ∃ G,
      logbook P G = logbook P E.F ∧ display s G = display s E.F + x ∧
      observable E G ∧
      CoupledLaw E.p (loads E G) E.A ∧ Distribution E.p (loads E G) E.A ∧
      (∀ i q, rhs (loads E G) i q = rhs E.J i q) ∧
      ∀ a : Sensor E,
        (∀ j, 0 ≤ heats E.p (loads E G) a.φ j) ∧
        physicalInput E.p a.φ = Flow.work E.p (loads E G) a.φ + ∑ i, heats E.p (loads E G) a.φ i ∧
        (∀ j : Fin 4, heats E.p (loads E G) a.φ j.succ = heats E.p E.J a.φ j.succ) ∧
        Flow.work E.p (loads E G) a.φ + shock E G a.φ =
          Flow.work E.p E.J a.φ + shock E E.F a.φ := by
  obtain ⟨d,hd,hs⟩ := Metric.mem_nhds_iff.mp (ambiguity P s hn)
  refine ⟨d,hd,fun x hx => ?_⟩
  obtain ⟨G,hg,he,ht⟩ := hs (show x ∈ Metric.ball (0:ℝ) d by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    exact hx)
  obtain ⟨hc,hD,hr,_⟩ := governing hg.1
  refine ⟨G,he,ht,hg,hc,hD,hr,fun a => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := balance hg a
  exact ⟨h₁,h₂,h₃,by rw [h₄,h₅]; ring⟩

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.identifiable
#print axioms Kasumi.Impact.Atlas.Calorimetry.common_record
