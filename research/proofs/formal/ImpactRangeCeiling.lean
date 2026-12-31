import ImpactRangeDensities

/-! A closed upper endpoint, including the case of a singleton heat constraint. The worst upper endpoint is the only candidate needed for a whole family. -/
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


def capAt (t : Trial) (G : StiffPhase.EOS) (ν k : ℝ) :=
  if transverse t.c (closure t.S)ᶜ = 0 then
    min (most t G ν k) (required t G) else most t G ν k

theorem top_allowed (t : Trial) (hc : ρ ∈ compatible t G ν k) : ρ ≤ capAt t G ν k := by
  have hu := hc.2.2.2.2
  have ht := hc.2.2.1
  rw [capAt]
  unfold heatDensities at ht
  split
  · rename_i h
    rw [if_pos h,mem_singleton_iff] at ht
    exact le_min hu ht.le
  exact hu

theorem within_top (t : Trial) (hc : ρ ∈ compatible t G ν k)
    (ha : ρ ≤ D) (hu : D ≤ capAt t G ν k) :
    D ∈ compatible t G ν k := by
  have ht := hc.2.2.1
  unfold capAt at hu
  refine ⟨hc.1,hc.2.1,?_,hc.2.2.2.1.trans ha,?_⟩
  · unfold heatDensities at ht ⊢
    split at hu
    · rename_i h
      rw [if_pos h,mem_singleton_iff] at ht ⊢
      exact le_antisymm (le_min_iff.mp hu).2 (ht.ge.trans ha)
    rename_i h
    rw [if_neg h,mem_Ioi] at ht ⊢
    exact ht.trans_le ha
  split at hu
  · exact (le_min_iff.mp hu).1
  exact hu

def Common (E : ι → Trial) (G : StiffPhase.EOS) (ν k ξ : ℝ) :=
  ∃ (ρ : ℝ) (hρ : 0 < ρ), ∀ i, Pinned (E i) G hρ ν k ξ

def safest (E : ι → Trial) (G : StiffPhase.EOS) (ν k : ℝ) :=
  sInf (range fun i => capAt (E i) G ν k)

theorem common_iff (hν : 0 < ν) (hk : 0 < k) (he : ξ ∈ Ioo (0:ℝ) 1) :
    Common E G ν k ξ ↔ ∀ i, safest E G ν k ∈ compatible (E i) G ν k := by
  constructor
  · rintro ⟨ρ,hρ,h⟩ i
    have hp j := (density_set (E j) G hρ hν hk he).mp (h j)
    have hl : ρ ∈ lowerBounds (range fun i => capAt (E i) G ν k) := by
      rintro _ ⟨j,rfl⟩
      exact top_allowed G _ (hp j)
    exact within_top G _ (hp i) (le_csInf ⟨_,i,rfl⟩ hl) (csInf_le ⟨_,hl⟩ ⟨i,rfl⟩)
  intro h
  cases isEmpty_or_nonempty ι with
  | inl hι => exact ⟨1,one_pos,fun i => isEmptyElim i⟩
  | inr hι =>
    obtain ⟨i⟩ := hι
    have hp := compatible_pos (E i) G hν (h i)
    exact ⟨_,hp,fun j => (density_set (E j) G hp hν hk he).mpr (h j)⟩

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.top_allowed
#print axioms Kasumi.Impact.Atlas.Realization.within_top
#print axioms Kasumi.Impact.Atlas.Realization.common_iff
