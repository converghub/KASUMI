import ImpactRangeCeiling

/-! A single pivot trial suffices. Every failed finite campaign at fixed EOS has a rejection involving one or two trials. A full transverse record also acts as a pivot for infinite families. -/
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


def Pair (t u : Trial) (G : StiffPhase.EOS) (ν k ξ : ℝ) :=
  ∃ (ρ : ℝ) (hρ : 0 < ρ), Pinned t G hρ ν k ξ ∧ Pinned u G hρ ν k ξ

theorem test_pivot (hν : 0 < ν) (hk : 0 < k) (he : ξ ∈ Ioo (0:ℝ) 1)
    (j : ι) (hp : ∀ i, capAt (E j) G ν k ≤ capAt (E i) G ν k) :
    Common E G ν k ξ ↔ ∀ i, Pair (E j) (E i) G ν k ξ := by
  constructor
  · rintro ⟨ρ,hρ,h⟩ i
    exact ⟨ρ,hρ,h j,h i⟩
  intro h
  have hs (i : ι) : capAt (E j) G ν k ∈ compatible (E i) G ν k := by
    obtain ⟨ρ,hρ,hj,hi⟩ := h i
    exact within_top G (E i) ((density_set (E i) G hρ hν hk he).mp hi)
      (top_allowed G (E j) ((density_set (E j) G hρ hν hk he).mp hj)) (hp i)
  have hρ := compatible_pos (E j) G hν (hs j)
  exact ⟨_,hρ,fun i => (density_set (E i) G hρ hν hk he).mpr (hs i)⟩

theorem test_full (hν : 0 < ν) (hk : 0 < k) (he : ξ ∈ Ioo (0:ℝ) 1)
    (j : ι) (hp : ¬ room (E j)) :
    Common E G ν k ξ ↔ ∀ i, Pair (E j) (E i) G ν k ξ := by
  constructor
  · rintro ⟨ρ,hρ,h⟩ i
    exact ⟨ρ,hρ,h j,h i⟩
  intro h
  have hs (i : ι) : required (E j) G ∈ compatible (E i) G ν k := by
    obtain ⟨ρ,hρ,hj,hi⟩ := h i
    have hh := ((density_set (E j) G hρ hν hk he).mp hj).2.2.1
    rw [heatDensities,if_pos (not_ne_iff.mp hp),mem_singleton_iff] at hh
    rw [← hh]
    exact (density_set (E i) G hρ hν hk he).mp hi
  have hρ := compatible_pos (E j) G hν (hs j)
  exact ⟨_,hρ,fun i => (density_set (E i) G hρ hν hk he).mpr (hs i)⟩

theorem finite_pair [Finite ι] (hν : 0 < ν) (hk : 0 < k) (he : ξ ∈ Ioo (0:ℝ) 1) :
    Common E G ν k ξ ↔ ∀ i j, Pair (E i) (E j) G ν k ξ := by
  constructor
  · rintro ⟨ρ,hρ,h⟩ i j
    exact ⟨ρ,hρ,h i,h j⟩
  intro h
  cases isEmpty_or_nonempty ι with
  | inl hι => exact ⟨1,one_pos,fun i => isEmptyElim i⟩
  | inr hι =>
    letI := Fintype.ofFinite ι
    obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (fun i => capAt (E i) G ν k)
      Finset.univ_nonempty
    exact (test_pivot E G hν hk he j (fun i => hj i (Finset.mem_univ i))).mpr (h j)

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.test_pivot
#print axioms Kasumi.Impact.Atlas.Realization.test_full
#print axioms Kasumi.Impact.Atlas.Realization.finite_pair
