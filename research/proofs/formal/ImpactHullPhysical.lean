import ImpactHullSetting

/-! For actual simultaneous observations, every sufficient upper bound is universal over the admissible trial family. Necessity transfers back for each calibrated setting with a null closed transverse sample. -/
noncomputable section
namespace Kasumi.Impact.Port.Hull
open Cone Set
open Atlas.Realization (Admissible Tail)
open Atlas.Cylinder hiding Pattern
open Design (Grid)

open Bracket (Box Holds Inside)
variable {t : ℚ} {n k p : ℕ} {x z : Heat} {a : Atom}

variable {F : Frame n} {b : Probe} {u v : QHeat} {w : Fin n → ℚ} {c R : ℝ}

open Coupled Atlas Atlas.Realization
open Crossing (Profile Params)
open Rail (Rig)
open Rim (Arc)


variable {s : Setting} {r : Rig} {g : Profile}

def Obs (F : Frame n) (s : Setting) (r : Rig) (g : Profile) :=
  ∀ i, |signal s F.t r g (F.sample i).atom - (F.y i:ℝ)| ≤ F.r i

def Found (F : Frame n) (s : Setting) :=
  ∃ x r g, Trial s F.t x r g ∧ Obs F s r g

def Physical (F : Frame n) (s : Setting) (a : Atom) (c R : ℝ) :=
  ∀ x r g, Trial s F.t x r g → Obs F s r g → |signal s F.t r g a-c| ≤ R

theorem in_range {T : ℝ} (ht : Trial s T x r g) : Admissible x :=
  Realization.admissible (show Experiment _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ from ht).field

theorem obs (ht : Trial s F.t x r g) : Obs F s r g ↔ Measured F x := by
  simp only [Obs,Measured,response ht]

theorem acceptable (hy : Found F s) : Compatible F := by
  obtain ⟨x,r,g,ht,ho⟩ := hy
  exact ⟨x,in_range ht,(obs ht).mp ho⟩

theorem found_iff (h : Ready F) (hs : Allowed s) : Found F s ↔ Compatible F := by
  refine ⟨acceptable,?_⟩
  rintro ⟨x,hx,hy⟩
  obtain ⟨r,g,ht⟩ := (attainable hs (Rat.cast_pos.mpr h.1)).mpr hx
  exact ⟨x,r,g,ht,(obs ht).mpr hy⟩

theorem physical (hh : Safe F a c R) (s : Setting) : Physical F s a c R := by
  intro x r g ht ho
  rw [response ht]
  exact hh x (in_range ht) ((obs ht).mp ho)

theorem physical_iff (h : Ready F) (hs : Allowed s) :
    Physical F s a c R ↔ Safe F a c R := by
  refine ⟨?_,fun hh => physical hh s⟩
  intro hh x hx hy
  obtain ⟨r,g,ht⟩ := (attainable hs (Rat.cast_pos.mpr h.1)).mpr hx
  rw [←response ht]
  exact hh _ _ _ ht ((obs ht).mpr hy)

theorem sharp_radius (h : Ready F) (hs : Allowed s) (hu : Feasible F u)
    {k : Rate n} (hk : Priced F b k) (he : F.lo = F.hi) (hf : b.lower = b.upper) :
    Physical F s b.atom c R ↔ ↑(spread F k) + |c-↑(midpoint F k)| ≤ R :=
  (physical_iff h hs).trans (exact_radius h hu hk he hf)

end Kasumi.Impact.Port.Hull
#print axioms Kasumi.Impact.Port.Hull.in_range
#print axioms Kasumi.Impact.Port.Hull.obs
#print axioms Kasumi.Impact.Port.Hull.acceptable
#print axioms Kasumi.Impact.Port.Hull.found_iff
#print axioms Kasumi.Impact.Port.Hull.physical
#print axioms Kasumi.Impact.Port.Hull.physical_iff
#print axioms Kasumi.Impact.Port.Hull.sharp_radius
