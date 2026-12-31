import ImpactMovingHeat
import ImpactResolvedIntegral

/-! The calibration of a material carries over with exactly the same
parameters, including the branches that infer them from temperatures. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine Resolved

variable (c : Vec) {x : X} {l r : Body} {g : Graph}

theorem calibration {d : GasDatum} {u : StiffPhase.EOS}
    (h : Calibrated d u l r (pull c x)) : Calibrated d u (body c l) (body c r) x := by
  cases d <;> exact h

theorem given_eos (hg : g.n ≠ 0) {M : Model} {u : Flow.Rates}
    (h : GivenEOS M g (pull c x) l r u) :
    GivenEOS M (graph c g) x (body c l) (body c r) (rates c u) := by
  have hz : (0 : ℝ) + dot (0 : Vec) c = 0 := by simp [dot]
  cases h with
  | time ht =>
    rw [rates_silent]
    exact .time (instant c hg ht)
  | pass f a b =>
    rw [rates_physical,hz]
    exact .pass (frame c hg f) (by rw [trace_body,trace_body,a]) b
  | front f a b h fit =>
    obtain ⟨ho,_,_,hw,hs⟩ := FrontHeat.boosted h c
    rw [rates_physical,hz,←hw,←hs]
    exact .front (frame c hg f) (gas c a) (gas c b) ho (fun hp => calibration c (fit hp))
  | @surface n D A f F a b hn hw h =>
    rw [rates_physical,capillary_power,←(Contact.invariant h c).2.2]
    refine .surface (F := Contact.boost F c) (frame c hg f) ?_ ?_ hn ?_ (Contact.boost_law h c)
    · rw [trace_body,a]
      rfl
    · rw [trace_body,b]
      rfl
    simp only [Contact.boost,Contact.dot_add,hn,hw]
  | solid f h fit =>
    rw [rates_physical,hz]
    have t := GivenEOS.solid (M := M) (frame c hg f) (solid_front c h) fit
    simp only [Interface.isentropic,Interface.heating,rate_body] at t ⊢
    exact t
  | slide f h =>
    rw [rates_physical,capillary_power,←sliding_body]
    exact .slide (frame c hg f) (slide c h)

variable {I : Type} {p : Flow.Mesh I} {J : Flow.Loads I} {M : I → Model} {A : Set X}

theorem labelled {e : Flow.Face I} (he : e.g.n ≠ 0) (h : Labelled M J e) :
    Labelled M (loads c J) (edge c e) := by
  intro i
  rw [loads_edge]
  exact given_eos c he (x := point (edge c e)) (by rw [edge_point c he]; exact h i)

theorem labelled_mesh (hp : Spatial p) (h : OnEdges (Labelled M J) p A) :
    OnEdges (Labelled M (loads c J)) (mesh c p) (pull c ⁻¹' A) :=
  edges_mesh c hp h fun _ => labelled c

theorem labelled_iff (hp : Spatial p) :
    OnEdges (Labelled M (loads c J)) (mesh c p) (pull c ⁻¹' A) ↔
      OnEdges (Labelled M J) p A := by
  refine ⟨fun h => ?_,labelled_mesh c hp⟩
  simpa only [mesh_cancel,loads_cancel,preimage_cancel] using
    labelled_mesh (-c) (spatial_mesh c hp) h

variable [Fintype I]

theorem admissible_field (hp : Spatial p) (h : AdmissibleField M p A) :
    AdmissibleField M (mesh c p) (pull c ⁻¹' A) := by
  obtain ⟨J,hj,hl⟩ := existence_iff.mp h
  exact existence_iff.mpr ⟨loads c J,coupled c hp hj,labelled_mesh c hp hl⟩

theorem admissible_field_iff (hp : Spatial p) :
    AdmissibleField M (mesh c p) (pull c ⁻¹' A) ↔ AdmissibleField M p A := by
  refine ⟨fun h => ?_,admissible_field c hp⟩
  simpa only [mesh_cancel,preimage_cancel] using
    admissible_field (-c) (spatial_mesh c hp) h

theorem regular_field (hp : Spatial p) (h : RegularField M p A) :
    RegularField M (mesh c p) (pull c ⁻¹' A) := by
  obtain ⟨J,hj,hl,hm⟩ := regular_iff.mp h
  exact regular_iff.mpr ⟨loads c J,coupled c hp hj,labelled_mesh c hp hl,measurable_heat c hp hm⟩

theorem regular_field_iff (hp : Spatial p) :
    RegularField M (mesh c p) (pull c ⁻¹' A) ↔ RegularField M p A := by
  refine ⟨fun h => ?_,regular_field c hp⟩
  simpa only [mesh_cancel,preimage_cancel] using
    regular_field (-c) (spatial_mesh c hp) h

theorem decoded_distribution (hp : Spatial p) (hc : Flow.SmoothFlux p)
    (h : AdmissibleField M p A) :
    Flow.Distribution (mesh c p) (decode M) (pull c ⁻¹' A) :=
  (field_law (admissible_field c hp h) (smooth_mesh c hc)).1

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.calibration
#print axioms Kasumi.Impact.Atlas.Boost.given_eos
#print axioms Kasumi.Impact.Atlas.Boost.labelled
#print axioms Kasumi.Impact.Atlas.Boost.labelled_mesh
#print axioms Kasumi.Impact.Atlas.Boost.labelled_iff
#print axioms Kasumi.Impact.Atlas.Boost.admissible_field
#print axioms Kasumi.Impact.Atlas.Boost.admissible_field_iff
#print axioms Kasumi.Impact.Atlas.Boost.regular_field
#print axioms Kasumi.Impact.Atlas.Boost.regular_field_iff
#print axioms Kasumi.Impact.Atlas.Boost.decoded_distribution
