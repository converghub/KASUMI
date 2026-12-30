import ImpactRangeNoncompact

/-! An uncalibrated experimental design. Each run can use its own shock strength, vorticity, laboratory speed, elapsed time, aperture and finite observation set. -/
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


structure Run where
  p : Params
  c : Arc
  M : ℝ
  ω : ℝ
  T : ℝ
  a : ℝ
  b : ℝ
  L : Finset ℝ
  y : ℝ
  z : ℝ
  x : Channels
  mach : 0 ≤ M
  gap : Rim.gap c < 1/p.γ
  time : 0 < T
  sensor : Band c a b

def stations (s : Run) := insert anchor (s.L : Set ℝ)

def Mounted (s : Run) (t : Trial) :=
  t.p = s.p ∧ t.c = s.c ∧ t.M = s.M ∧ t.ω = s.ω ∧ t.T = s.T ∧
  t.a = s.a ∧ t.b = s.b ∧ t.S = stations s ∧ t.x = s.x ∧
  t.v 1 = s.y ∧ t.v 2 = s.z ∧ (∀ z ∈ s.L, t.f.u z = t.f.u anchor)

def Kinematic (s : Run) := s.M = 0 → s.y = 0 ∧ s.z = 0

theorem mounting (s : Run) : (∃ t, Mounted s t) ↔ Kinematic s := by
  constructor
  · rintro ⟨t,_,_,hm,_,_,_,_,_,_,hy,hz,_⟩ hs
    rw [←hy,←hz]
    exact transverse_zero t.p t.reading (hm.trans hs)
  intro h
  obtain ⟨f,v,hf,hy,hz,hL⟩ := calibrate s.p s.mach s.y s.z s.ω h s.L
  exact ⟨⟨s.p,s.c,v,s.M,s.ω,s.T,s.a,s.b,stations s,f,s.x,s.mach,hf,
    mem_insert _ _,s.gap,s.time,s.sensor⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hy,hz,hL⟩

theorem station_data {s : Run} {t : Trial} (ht : Mounted s t) :
    room t ∧ surplus t = s.x 0/exposure s.T s.a s.b ∧
    load t = stress s.T s.a s.b s.x ∧
    (aligned t ν k ↔ Tail s.x ∧ Line s.T ν k s.x) := by
  obtain ⟨_,_,_,_,hT,ha,hb,hS,hx,_,_,_⟩ := ht
  have hs : t.S.Finite := hS ▸ (s.L.finite_toSet.insert anchor)
  have hn := no_atoms t.c hs
  constructor
  · intro hc
    have he := measure_union_le (μ:=transverse t.c) (closure t.S) (closure t.S)ᶜ
    rw [union_compl_self,hc,hn,add_zero] at he
    exact not_le.mpr (open_section t.c) he
  simp only [surplus,visible,mass,Measure.restrict_eq_zero.mpr hn,integral_zero_measure,
    mul_zero,sub_zero,load,aligned,hx,hT,ha,hb,and_self,iff_self]

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.mounting
#print axioms Kasumi.Impact.Atlas.Realization.station_data
