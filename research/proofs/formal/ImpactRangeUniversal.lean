import ImpactRangeImage

/-! A single laboratory frame and a single template of gas germs work for every observation period, arc, subband, thermal target and prescribed baseline condensed-phase thermodynamics. Material choices and drives can depend on the experiment. -/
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


def Universal (p : Params) (M ω : ℝ) (f : Profile) (v : Vec) : Prop :=
  Calibration p f v M ω ∧
  ∀ (G : StiffPhase.EOS) (c : Arc) (T a b ξ : ℝ) (S : Set ℝ),
    anchor ∈ S → Rim.gap c < 1/p.γ → 0 < T → Band c a b → ξ ∈ Ioo (0:ℝ) 1 →
    (∀ x w,
      (∃ r g, Experiment p G c v M ω T a b S f ξ x r g ∧ exposure T a b*material r = w) ↔
        Share p c T a b S f (x 0) w ∧ Tail x) ∧
    (∀ x, (∃ r g, Experiment p G c v M ω T a b S f ξ x r g) ↔
      visible p c T a b S f < x 0 ∧ Tail x) ∧
    (transverse c (closure S) = 0 →
      (∀ x, (∃ r g, Experiment p G c v M ω T a b S f ξ x r g) ↔ Admissible x) ∧
      (∀ x w, (∃ r g, Experiment p G c v M ω T a b S f ξ x r g ∧ exposure T a b*material r = w) ↔
        w ∈ Ioo 0 (x 0) ∧ Tail x))

theorem universal (hM : 0 ≤ M) (hc : Calibration p f v M ω) : Universal p M ω f v := by
  refine ⟨hc,?_⟩
  intro U u t i j k s ha hp ht hb he
  exact ⟨joint p U hM hc ha hp ht hb he,
    all_integrals p U hM hc ha hp ht hb he,
    fun hs => ⟨onto p U hM hc ha hp ht hb he hs,all_splits p U hM hc ha hp ht hb he hs⟩⟩

theorem all_mach (hM : 0 ≤ M) (y z ω : ℝ) (L : Finset ℝ) :
    (∃ f v, Universal p M ω f v ∧ v 1 = y ∧ v 2 = z ∧ (∀ t ∈ L, f.u t = f.u anchor)) ↔
      (M = 0 → y = 0 ∧ z = 0) := by
  constructor
  · rintro ⟨f,v,hu,rfl,rfl,_⟩
    exact transverse_zero p hu.1
  intro hs
  obtain ⟨g,u,hg,h₁,h₂,hv⟩ := calibrate p hM y z ω hs L
  exact ⟨g,u,universal p hM hg,h₁,h₂,hv⟩

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.universal
#print axioms Kasumi.Impact.Atlas.Realization.all_mach
