import ImpactRangeFront

/-! A null closed sample set is consistent with every positive integral. On such data the material heat alone is the (unattained) lower endpoint for the shock heat. -/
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


theorem air_image (f : Profile) (hs : transverse c (closure S) = 0) (hh : 0 < h) :
    ∃ g : Profile, Preserves S f g ∧ air g c = h := by
  obtain ⟨g,hg,_,he⟩ :=
    (sparse f.smooth.continuous.integrableOn_Ioc (open_section c) hs).mpr hh
  exact ⟨g,hg,he⟩

theorem no_atoms (c : Arc) (hs : S.Finite) : transverse c (closure S) = 0 := by
  rw [hs.isClosed.closure_eq,transverse]
  exact hs.measure_zero _

theorem blind (hs : transverse c (closure S) = 0) :
    Allowed r c T a b S f h ↔ 2*T*(b-a)*material r < h := by
  have ha : transverse c (closure S)ᶜ ≠ 0 := by
    intro h
    have he := measure_union_le (μ:=transverse c) (closure S) (closure S)ᶜ
    rw [union_compl_self,h,hs,add_zero] at he
    exact not_le.mpr (open_section c) he
  rw [Allowed,if_neg ha,floorHeat,mass,Measure.restrict_eq_zero.mpr hs,integral_zero_measure,
    value,mul_zero,zero_add]

theorem available (hs : transverse c (closure S) = 0) (v : Vec) (hD : r.D = 0)
    (hT : 0 < T) (hab : a < b) :
    (∃ g : Profile, Preserves S f g ∧ (report r g c v T a b).front = h) ↔
      2*T*(b-a)*material r < h :=
  (front_image v hD hT hab).trans (blind hs)

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.air_image
#print axioms Kasumi.Impact.Atlas.Realization.no_atoms
#print axioms Kasumi.Impact.Atlas.Realization.blind
#print axioms Kasumi.Impact.Atlas.Realization.available
