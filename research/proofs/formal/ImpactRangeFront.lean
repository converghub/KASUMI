import ImpactRangeArc

/-! For a fixed chamber and fixed material the attainable shock integral is a point or a strict right half-line. The criterion uses the closed sample set, with no countability assumption. -/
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


def floorHeat (r : Rig) (c : Arc) (T a b : ℝ) (S : Set ℝ) (f : Profile) :=
  value r T a b (mass (transverse c) S f)

def Allowed (r : Rig) (c : Arc) (T a b : ℝ) (S : Set ℝ) (f : Profile) (h : ℝ) :=
  if transverse c (closure S)ᶜ = 0 then h = floorHeat r c T a b S f else
    floorHeat r c T a b S f < h

theorem monotone_value (r : Rig) (hT : 0 < T) (hab : a < b) :
    StrictMono (value r T a b) :=
  fun _ _ h => mul_lt_mul_of_pos_left
    (add_lt_add_right (mul_lt_mul_of_pos_left h (Crossing.factor_pos r.p)) _)
    (mul_pos (by positivity) (sub_pos.mpr hab))

theorem allowed_iff (hT : 0 < T) (hab : a < b) :
    Allowed r c T a b S f h ↔
      ∃ s, Multiplicity (transverse c) S f s ∧ value r T a b s = h := by
  have hp := monotone_value r hT hab
  constructor
  · intro hh
    let t := (h/(2*T*(b-a))-material r)/Crossing.heatFactor r.p
    have ht : value r T a b t = h := by
      have hd := Crossing.factor_pos r.p
      rw [value,show t = _ from rfl,mul_div_cancel₀ _ hd.ne',sub_add_cancel,
        mul_div_cancel₀ _ (mul_pos (by positivity) (sub_pos.mpr hab)).ne']
    refine ⟨t,?_,ht⟩
    rw [Allowed,←ht,floorHeat] at hh
    unfold Multiplicity
    split at hh <;> simp only [*,↓reduceIte] <;> first | exact hp.injective hh | exact hp.lt_iff_lt.mp hh
  rintro ⟨s,hs,rfl⟩
  simp only [Multiplicity] at hs
  simp only [Allowed,floorHeat,hp.lt_iff_lt,hp.injective.eq_iff]
  exact hs

theorem front_image (v : Vec) (hD : r.D = 0) (hT : 0 < T) (hab : a < b) :
    (∃ g : Profile, Preserves S f g ∧ (report r g c v T a b).front = h) ↔
      Allowed r c T a b S f h := by
  rw [allowed_iff hT hab]
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨_,mass_necessary g.smooth.continuous.integrableOn_Ioc hg,
      (factorization g v c hD hT hab).symm⟩
  rintro ⟨s,hs,rfl⟩
  obtain ⟨g,hg,_,he⟩ := (image f.smooth.continuous.integrableOn_Ioc).mpr hs
  exact ⟨g,hg,(factorization g v c hD hT hab).trans (congrArg (value r T a b) he)⟩

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.monotone_value
#print axioms Kasumi.Impact.Atlas.Realization.allowed_iff
#print axioms Kasumi.Impact.Atlas.Realization.front_image
