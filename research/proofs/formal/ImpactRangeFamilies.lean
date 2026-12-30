import ImpactRangeCampaign

/-! For a finite set of incompletely sampled trials, sharing a prescribed viscosity and spring reduces to one heat ratio per trial plus sign constraints. -/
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


theorem finite_data [Finite ι] :
    UniformData E ν k ↔ ∀ i, aligned (E i) ν k ∧ 0 < surplus (E i) := by
  constructor
  · rintro ⟨ha,_,D,hD,hx⟩ i
    exact ⟨ha i,(mul_pos hD (growth_pos _)).trans_le (hx i)⟩
  intro h
  obtain ⟨L,hL⟩ := Finite.bddAbove_range (fun i => load (E i))
  refine ⟨fun i => (h i).1,⟨L,fun i => hL ⟨i,rfl⟩⟩,?_⟩
  cases isEmpty_or_nonempty ι with
  | inl hι => exact ⟨1,one_pos,fun i => isEmptyElim i⟩
  | inr hι =>
    letI := Fintype.ofFinite ι
    obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ
      (fun i => surplus (E i)/growth (E i).p) Finset.univ_nonempty
    exact ⟨_,div_pos (h j).2 (growth_pos _),fun i =>
      (le_div_iff₀ (growth_pos _)).mp (hj i (Finset.mem_univ i))⟩

theorem finite_campaign [Finite ι] (hν : 0 < ν) (hk : 0 < k) (he : ξ ∈ Ioo (0:ℝ) 1)
    (hs : ∀ i, room (E i)) :
    Campaign E G ν k ξ ↔ ∀ i, aligned (E i) ν k ∧ 0 < surplus (E i) :=
  (uniform_campaign E G hν hk he hs).trans (finite_data E)

def fingerprint (t : Trial) := demand t.x / t.x 2 / t.T

theorem fingerprint_pos (t : Trial) (ht : Tail t.x) : 0 < fingerprint t :=
  div_pos (div_pos (sub_pos.mpr ht.2.2.2.1) ht.2.1) t.time

theorem calibrated_line (t : Trial) (hν : 0 < ν) (ht : Tail t.x) :
    Line t.T ν k t.x ↔ fingerprint t = 7*k/(2*ν) := by
  rw [fingerprint,div_eq_iff t.time.ne',line_ratio hν ht.2.1]

theorem choose_spring [Finite ι] (hν : 0 < ν) (he : ξ ∈ Ioo (0:ℝ) 1)
    (hs : ∀ i, room (E i)) :
    (∃ k > 0, Campaign E G ν k ξ) ↔
    (∀ i, Tail (E i).x ∧ 0 < surplus (E i)) ∧ ∀ i j, fingerprint (E i) = fingerprint (E j) := by
  constructor
  · rintro ⟨k,hk,hc⟩
    have h := (finite_campaign E G hν hk he hs).mp hc
    have hh i := (calibrated_line (E i) hν (h i).1.1).mp (h i).1.2
    exact ⟨fun i => ⟨(h i).1.1,(h i).2⟩,fun i j => (hh i).trans (hh j).symm⟩
  rintro ⟨h,hf⟩
  cases isEmpty_or_nonempty ι with
  | inl hι =>
    exact ⟨1,one_pos,(finite_campaign E G hν one_pos he hs).mpr (fun i => isEmptyElim i)⟩
  | inr hι =>
    obtain ⟨j⟩ := hι
    let k := fingerprint (E j)*(2*ν)/7
    have hk : 0 < k := div_pos (mul_pos (fingerprint_pos (E j) (h j).1)
      (mul_pos two_pos hν)) (by norm_num)
    refine ⟨k,hk,(finite_campaign E G hν hk he hs).mpr fun i =>
      ⟨⟨(h i).1,(calibrated_line (E i) hν (h i).1).mpr ?_⟩,(h i).2⟩⟩
    rw [hf i j]
    unfold k
    field_simp

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.finite_data
#print axioms Kasumi.Impact.Atlas.Realization.finite_campaign
#print axioms Kasumi.Impact.Atlas.Realization.fingerprint_pos
#print axioms Kasumi.Impact.Atlas.Realization.calibrated_line
#print axioms Kasumi.Impact.Atlas.Realization.choose_spring
