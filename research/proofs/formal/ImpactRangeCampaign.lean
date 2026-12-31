import ImpactRangeCoalition

/-! Complete criterion with a tunable pressure shift. There are no bounds on the number of experiments, gas exponents, incident strengths or vorticities. -/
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


theorem build_test (t : Trial) (hν : 0 < ν) (hk : 0 < k) (he : ξ ∈ Ioo (0:ℝ) 1)
    (hs : room t) (ht : aligned t ν k) (hρ : 0 < ρ)
    (hL : load t ≤ ρ*ν*height G^4)
    (hD : ratioCeiling G*growth t.p ≤ surplus t*Real.sqrt ρ) :
    Pinned t (infill G hρ hk) hρ ν k ξ := by
  let H := infill G hρ hk
  have hp : 1 ≤ H.pInf := by
    change 1 ≤ G.pInf+1+ρ*(k*height G^2)
    exact le_trans (le_add_of_nonneg_left G.stiff) (le_add_of_nonneg_right (by positivity))
  have hh : hot t H ρ := by
    rw [hot,if_neg hs]
    exact (comparison_above t.p H hp).trans_le hD
  refine (pinned_iff t H hρ hν he).mpr ⟨ht,hh,(load_iff t H hρ hν ht).mp ?_⟩
  exact adequate ht.2 (block_positive _ t.range.ordered) hν hk t.time ht.1.2.1
    (hardened t.p G hρ hk)
    ((window_iff t.range.ordered).mp (hL.trans (thick t.p H hρ hν)))

theorem uniform_campaign (hν : 0 < ν) (hk : 0 < k) (he : ξ ∈ Ioo (0:ℝ) 1)
    (hs : ∀ i, room (E i)) :
    Campaign E G ν k ξ ↔ UniformData E ν k := by
  constructor
  · rintro ⟨H,_,_,_,_,h⟩
    exact necessary_data E H hν he h
  rintro ⟨ht,⟨L,hL⟩,D,hD,hb⟩
  obtain ⟨ρ,hρ,hd,hl⟩ := density_budget G hD hν L (ratioCeiling_pos G)
  refine ⟨infill G hρ hk,rfl,rfl,rfl,?_,ρ,hρ,fun i =>
    build_test G (E i) hν hk he (hs i) (ht i) hρ ((hL i).trans hl) ?_⟩
  · exact (le_add_of_nonneg_right zero_le_one).trans (le_add_of_nonneg_right (by positivity))
  have he₁ := mul_le_mul_of_nonneg_right hd (growth_pos (E i).p).le
  have he₂ := mul_le_mul_of_nonneg_right (hb i) (Real.sqrt_nonneg ρ)
  linarith only [he₁,he₂]

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.build_test
#print axioms Kasumi.Impact.Atlas.Realization.uniform_campaign
