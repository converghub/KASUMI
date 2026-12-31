import ImpactRangePivot

/-! An arbitrary family with residual freedom at each trial. The gas-side law and the solution profile may vary. The two condensed streams must keep one shared material and exchange fraction. -/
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

variable {B J Q A : ℝ} {d : Drive}

variable {ν k ξ L D : ℝ}

variable {ι : Type*} (E : ι → Trial) (G : StiffPhase.EOS)


def Campaign (E : ι → Trial) (G : StiffPhase.EOS) (ν k ξ : ℝ) :=
  ∃ G' : StiffPhase.EOS, G'.γ = G.γ ∧ G'.cv = G.cv ∧ G'.q = G.q ∧ G.pInf ≤ G'.pInf ∧
    Common E G' ν k ξ

def UniformData (E : ι → Trial) (ν k : ℝ) :=
  (∀ i, aligned (E i) ν k) ∧ (∃ L, ∀ i, load (E i) ≤ L) ∧
    ∃ D > (0:ℝ), ∀ i, D*growth (E i).p ≤ surplus (E i)

theorem fraction (t : Trial) (hs : room t) (hρ : 0 < ρ) :
    hot t G ρ ↔ material (base t.p G hρ) < surplus t := by
  rw [hot,if_neg hs,←inverse_sqrt t.p G hρ,mul_lt_mul_iff_of_pos_right (Real.sqrt_pos.mpr hρ)]

theorem charged (t : Trial) (hρ : 0 < ρ) (hh : hot t G ρ) :
    (ratioFloor G/Real.sqrt ρ)*growth t.p < surplus t := by
  have hp := Real.sqrt_pos.mpr hρ
  rw [div_mul_eq_mul_div,div_lt_iff₀ hp]
  apply lt_of_lt_of_le (comparison_below t.p G)
  unfold hot at hh
  split at hh
  · exact hh.le
  exact hh.le

theorem necessary_data (hν : 0 < ν) (he : ξ ∈ Ioo (0:ℝ) 1)
    (h : Common E G ν k ξ) : UniformData E ν k := by
  obtain ⟨ρ,hρ,h⟩ := h
  have hf (i : ι) := (pinned_iff (E i) G hρ hν he).mp (h i)
  refine ⟨fun i => (hf i).1,⟨(ρ+ρ*CubicFlux.saturation G.γ)*ν*height G^4,?_⟩,
    ⟨_,div_pos (ratioFloor_pos G) (Real.sqrt_pos.mpr hρ),
      fun i => (charged G (E i) hρ (hf i).2.1).le⟩⟩
  intro i
  have hi := ((load_iff (E i) G hρ hν (hf i).1).mpr (hf i).2.2).1
  exact ((window_iff (E i).range.ordered).mpr hi).trans (wall_upper (E i).p G hρ hν)

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.fraction
#print axioms Kasumi.Impact.Atlas.Realization.charged
#print axioms Kasumi.Impact.Atlas.Realization.necessary_data
