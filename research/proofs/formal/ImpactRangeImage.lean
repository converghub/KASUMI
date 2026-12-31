import ImpactRangeSamples

/-! Exact joint image of the five heat integrals together with the shock allocation. Germs may be specified on a set of arbitrary cardinality and positive measure. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Realization
open Coupled MeasureTheory Set Filter
open scoped Topology

open Cylinder
open Crossing (Profile Params)
open Rail (Rig Drive)
open Rim (Arc)

variable {f g : Profile} {S : Set ℝ} {μ : Measure ℝ} {h : ℝ}

variable {r q : Rig} {c : Arc} {T a b M N ω ρ : ℝ} {v : Vec} {x : Channels}

variable (p : Params) (G : StiffPhase.EOS) {d : Drive} {ξ : ℝ}


theorem visible_necessary (hr : Experiment p G c v M ω T a b S f ξ x r g) :
    Share p c T a b S f (x 0) (exposure T a b * material r) := by
  have hh := hr.field
  have hv := (channels g c 0 hh.fixed hh.time hh.range.ordered).mp (hh.heat 0)
  rw [←hr.materialLaw.gas,←specification hh.time hh.range.ordered]
  exact (front_image 0 hh.fixed hh.time hh.range.ordered).mp ⟨g,hr.sample,hv.1⟩

variable (hM : 0 ≤ M) (hc : Calibration p f v M ω) (ha : anchor ∈ S)
    (hp : Rim.gap c < 1/p.γ) (hT : 0 < T) (hb : Band c a b) (he : ξ ∈ Ioo (0:ℝ) 1)
include hM hc ha hp hT hb he

theorem joint (x : Channels) (w : ℝ) :
    (∃ r g, Experiment p G c v M ω T a b S f ξ x r g ∧ exposure T a b*material r = w) ↔
      Share p c T a b S f (x 0) w ∧ Tail x := by
  constructor
  · rintro ⟨r,g,hr,rfl⟩
    exact ⟨visible_necessary p G hr,(admissible hr.field).2⟩
  rintro ⟨hw,hx⟩
  exact prepare p G hM hc ha ((general_share p _ hp hT hb he).mpr
    ⟨hw,hx,raised p G hb.ordered _⟩)

theorem all_integrals (x : Channels) :
    (∃ r g, Experiment p G c v M ω T a b S f ξ x r g) ↔
      visible p c T a b S f < x 0 ∧ Tail x := by
  rw [←splits,←exists_and_right]
  constructor
  · rintro ⟨r,g,hr⟩
    exact ⟨_,(joint p G hM hc ha hp hT hb he x _).mp ⟨r,g,hr,rfl⟩⟩
  rintro ⟨w,hw⟩
  obtain ⟨r,g,hr,_⟩ := (joint p G hM hc ha hp hT hb he x w).mpr hw
  exact ⟨r,g,hr⟩

theorem all_splits (hs : transverse c (closure S) = 0) (x : Channels) (w : ℝ) :
    (∃ r g, Experiment p G c v M ω T a b S f ξ x r g ∧ exposure T a b*material r = w) ↔
      w ∈ Ioo 0 (x 0) ∧ Tail x := by
  rw [joint p G hM hc ha hp hT hb he,sparse_share p hs]

theorem onto (hs : transverse c (closure S) = 0) (x : Channels) :
    (∃ r g, Experiment p G c v M ω T a b S f ξ x r g) ↔ Admissible x := by
  rw [all_integrals p G hM hc ha hp hT hb he,visible,mass,
    Measure.restrict_eq_zero.mpr hs,integral_zero_measure,mul_zero]
  rfl

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.visible_necessary
#print axioms Kasumi.Impact.Atlas.Realization.joint
#print axioms Kasumi.Impact.Atlas.Realization.all_integrals
#print axioms Kasumi.Impact.Atlas.Realization.all_splits
#print axioms Kasumi.Impact.Atlas.Realization.onto
