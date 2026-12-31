import ImpactRangePlan

/-! An all-Mach, multi-run image theorem for the cylindrical coupled family. Only measured quantities and requested geometry occur on the right. The existential side keeps the same condensed EOS, density, viscosity, spring and exchange fraction for every run. -/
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


variable (R : ι → Run)

def JointRun (R : ι → Run) (G : StiffPhase.EOS) (ν k ξ : ℝ) :=
  ∃ E : ι → Trial, (∀ i, Mounted (R i) (E i)) ∧ Campaign E G ν k ξ

def Conditions (R : ι → Run) (ν k : ℝ) :=
  (∀ i, Kinematic (R i) ∧ Tail (R i).x ∧ Line (R i).T ν k (R i).x) ∧
  (∃ L, ∀ i, stress (R i).T (R i).a (R i).b (R i).x ≤ L) ∧
  ∃ D > (0:ℝ), ∀ i, D*growth (R i).p ≤ (R i).x 0 / exposure (R i).T (R i).a (R i).b

theorem all_runs (hν : 0 < ν) (hk : 0 < k) (he : ξ ∈ Ioo (0:ℝ) 1) :
    JointRun R G ν k ξ ↔ Conditions R ν k := by
  constructor
  · rintro ⟨F,hF,h⟩
    obtain ⟨ht,⟨B,hB⟩,D,hD,hd⟩ := (uniform_campaign F G hν hk he
      (fun i => (station_data (ν:=ν) (k:=k) (hF i)).1)).mp h
    refine ⟨fun i => ⟨(mounting _).mp ⟨_,hF i⟩, (station_data (ν:=ν) (k:=k) (hF i)).2.2.2.mp (ht i)⟩,
      ⟨B,?_⟩,D,hD,?_⟩
    · intro i
      rw [← (station_data (ν:=ν) (k:=k) (hF i)).2.2.1]
      exact hB i
    intro i
    rw [← (station_data (ν:=ν) (k:=k) (hF i)).2.1,← (hF i).1]
    exact hd i
  rintro ⟨ht,⟨B,hB⟩,D,hD,hd⟩
  choose F hF using fun i => (mounting _).mpr (ht i).1
  refine ⟨F,hF,(uniform_campaign F G hν hk he (fun i => (station_data (ν:=ν) (k:=k) (hF i)).1)).mpr
    ⟨fun i => (station_data (ν:=ν) (k:=k) (hF i)).2.2.2.mpr (ht i).2,⟨B,?_⟩,D,hD,?_⟩⟩
  · intro i
    rw [(station_data (ν:=ν) (k:=k) (hF i)).2.2.1]
    exact hB i
  intro i
  rw [(station_data (ν:=ν) (k:=k) (hF i)).2.1,(hF i).1]
  exact hd i

theorem finite_runs [Finite ι] (hν : 0 < ν) (hk : 0 < k) (he : ξ ∈ Ioo (0:ℝ) 1) :
    JointRun R G ν k ξ ↔
    ∀ i, Kinematic (R i) ∧ Admissible (R i).x ∧ Line (R i).T ν k (R i).x := by
  have hp i := exposure_pos (R i).time (R i).sensor.ordered
  constructor
  · rintro ⟨F,hF,h⟩ i
    obtain ⟨ha,hs⟩ := (finite_campaign F G hν hk he
      (fun j => (station_data (ν:=ν) (k:=k) (hF j)).1)).mp h i
    rw [(station_data (ν:=ν) (k:=k) (hF i)).2.1,lt_div_iff₀ (hp i),zero_mul] at hs
    rw [(station_data (ν:=ν) (k:=k) (hF i)).2.2.2] at ha
    exact ⟨(mounting _).mp ⟨_,hF i⟩,⟨hs,ha.1⟩,ha.2⟩
  intro h
  choose F hF using fun i => (mounting _).mpr (h i).1
  refine ⟨F,hF,(finite_campaign F G hν hk he (fun i => (station_data (ν:=ν) (k:=k) (hF i)).1)).mpr ?_⟩
  intro i
  rw [(station_data (ν:=ν) (k:=k) (hF i)).2.1,(station_data (ν:=ν) (k:=k) (hF i)).2.2.2]
  exact ⟨⟨(h i).2.1.2,(h i).2.2⟩,div_pos (h i).2.1.1 (hp i)⟩

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.all_runs
#print axioms Kasumi.Impact.Atlas.Realization.finite_runs
