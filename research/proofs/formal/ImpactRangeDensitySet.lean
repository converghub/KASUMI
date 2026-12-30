import ImpactRangeRequirements

/-! Attainable reference densities, without quantifying over profiles, velocities or deformations. A full transverse record imposes equality, even for data collected only on a dense subset. -/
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

variable (t : Trial) (G : StiffPhase.EOS)


theorem pinned_iff (hρ : 0 < ρ) (hν : 0 < ν) (he : ξ ∈ Ioo (0:ℝ) 1) :
    Pinned t G hρ ν k ξ ↔ aligned t ν k ∧ hot t G ρ ∧ loadBand t G ρ ν k := by
  rw [solver,pinned (reference t.p G hρ t.gap t.time t.range) hν he,thermal t G hρ]
  constructor
  · rintro ⟨hh,ht,hl,hb⟩
    exact ⟨⟨ht,hl⟩,hh,(load_iff t G hρ hν ⟨ht,hl⟩).mp hb⟩
  rintro ⟨ht,hh,hb⟩
  exact ⟨hh,ht.1,ht.2,(load_iff t G hρ hν ht).mpr hb⟩

def required (t : Trial) (G : StiffPhase.EOS) :=
  (material (standard t.p G)/surplus t)^2

def heatDensities (t : Trial) (G : StiffPhase.EOS) : Set ℝ :=
  if transverse t.c (closure t.S)ᶜ = 0 then {required t G} else Ioi (required t G)

theorem heatDensities_iff (hρ : 0 < ρ) :
    hot t G ρ ↔ 0 < surplus t ∧ ρ ∈ heatDensities t G := by
  have hm := material_pos (standard t.p G)
  have hp : hot t G ρ → 0 < surplus t := by
    intro hh
    have hu : material (standard t.p G) ≤ surplus t*Real.sqrt ρ := by
      unfold hot at hh
      split at hh
      · exact hh.le
      exact hh.le
    exact pos_of_mul_pos_left (hm.trans_le hu) (Real.sqrt_nonneg _)
  rw [← and_iff_right_of_imp hp]
  apply and_congr_right
  intro hs
  have hq := div_pos hm hs
  rw [hot,heatDensities,required,mul_comm (surplus t)]
  split
  · rw [mem_singleton_iff,← div_eq_iff hs.ne']
    exact ⟨fun h => by rw [h,Real.sq_sqrt hρ.le],
      fun h => h.symm ▸ (Real.sqrt_sq hq.le).symm⟩
  rw [mem_Ioi,← div_lt_iff₀ hs]
  exact (sq_lt_sq₀ hq.le (Real.sqrt_nonneg ρ)).symm.trans (by rw [Real.sq_sqrt hρ.le])

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.pinned_iff
#print axioms Kasumi.Impact.Atlas.Realization.heatDensities_iff
