import ImpactRangeRatio

/-! Sharp split and total-heat tests. At full visibility even the split is fixed. On a sparse closed observation set all strictly positive splits are attainable. -/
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


theorem sparse_share {w : ℝ} (hs : transverse c (closure S) = 0) :
    Share p c T a b S f h w ↔ w ∈ Ioo 0 h := by
  have ha : transverse c (closure S)ᶜ ≠ 0 := by
    intro h
    have he := measure_union_le (μ:=transverse c) (closure S) (closure S)ᶜ
    rw [union_compl_self,h,hs,add_zero] at he
    exact not_le.mpr (open_section c) he
  rw [Share,if_neg ha,visible,mass,Measure.restrict_eq_zero.mpr hs,integral_zero_measure,
    mul_zero,zero_add,mem_Ioo]

theorem exact_share {w : ℝ} (hp : Rim.gap c < 1/p.γ) (hT : 0 < T) (hb : Band c a b)
    (he : ξ ∈ Ioo (0:ℝ) 1) (hs : transverse c (closure S) = 0) :
    Separated p G c T a b S f x ξ w ↔
      w ∈ Ioo 0 (x 0) ∧ Tail x ∧ demand x ≤ ceiling p G a b := by
  rw [general_share p G hp hT hb he,sparse_share p hs]

theorem splits :
    (∃ w, Share p c T a b S f h w) ↔ visible p c T a b S f < h := by
  unfold Share
  let y := visible p c T a b S f
  constructor
  · rintro ⟨w,hw,hh⟩
    split at hh <;> linarith only [hw,hh]
  intro hh
  by_cases hC : transverse c (closure S)ᶜ = 0
  · exact ⟨h-y,sub_pos.mpr hh,by rw [if_pos hC]; exact (add_sub_cancel _ _).symm⟩
  refine ⟨(h-y)/2,half_pos (sub_pos.mpr hh),?_⟩
  rw [if_neg hC]
  unfold y
  linarith only [hh]

theorem variable_density (hp : Rim.gap c < 1/p.γ) (hT : 0 < T) (hb : Band c a b)
    (he : ξ ∈ Ioo (0:ℝ) 1) :
    (∃ w, Separated p G c T a b S f x ξ w) ↔
      visible p c T a b S f < x 0 ∧ Tail x ∧ demand x ≤ ceiling p G a b := by
  simp only [general_share p G hp hT hb he,exists_and_right,splits]

theorem variable_offset (hp : Rim.gap c < 1/p.γ) (hT : 0 < T) (hb : Band c a b)
    (he : ξ ∈ Ioo (0:ℝ) 1) :
    (∃ (s : ℝ), 0 ≤ s ∧ ∃ (w : ℝ), Separated p (raise G a b s) c T a b S f x ξ w) ↔
      visible p c T a b S f < x 0 ∧ Tail x := by
  constructor
  · rintro ⟨s,_,hh⟩
    have ha := (variable_density p (raise G a b s) hp hT hb he).mp hh
    exact ⟨ha.1,ha.2.1⟩
  rintro ⟨hv,hx⟩
  exact ⟨demand x,(sub_pos.mpr hx.2.2.2.1).le,
    (variable_density p _ hp hT hb he).mpr ⟨hv,hx,raised p G hb.ordered _⟩⟩

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.sparse_share
#print axioms Kasumi.Impact.Atlas.Realization.exact_share
#print axioms Kasumi.Impact.Atlas.Realization.splits
#print axioms Kasumi.Impact.Atlas.Realization.variable_density
#print axioms Kasumi.Impact.Atlas.Realization.variable_offset
