import ImpactSurfaceStamp

/-! Change of chart via weak differentiation of the phase label. The formula includes coincident cuts and reversed coordinates. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Surface
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine

variable {α : Type} {g : Graph} {p : Patch α} {u : α → ℝ} {A : Set X}

def Represents (p : Patch α) (u : α → ℝ) (g : Graph) (A : Set X) :=
  ∀ᵐ x ∂volume, x ∈ A → u (select p x) = if level g x ≤ 0 then 0 else 1

def canonical (g : Graph) : Patch ℝ := .split g (.leaf 0) (.leaf 1)

theorem canonical_area (g : Graph) (f : Function3) (φ : Scalar) :
    surface (canonical g) (encoded g f id) φ = area g f φ := by
  rw [canonical,surface_split,surface_leaf,surface_leaf,zero_add,zero_add]
  have e : encoded g f id ∘ meet g (.leaf 0) (.leaf 1) = f := by
    funext y
    simp only [Function.comp_apply,encoded,stamp,point,meet,near,id,transverse,sub_zero,
      one_mul,face,project_ins]
  rw [e]

theorem recombine (h : Represents p u g A) {f : Function3} (hf : Continuous f)
    {φ : Scalar} (hp : Test φ) (hs : tsupport φ ⊆ A) :
    surface p (encoded g f u) φ = area g f φ := by
  have a := (encoded_weak u g hf p).equation φ hp
  have b := (encoded_weak id g hf (canonical g)).equation φ hp
  rw [canonical_area] at b
  have he : (∫ x, Wedge.work φ (readout p (labelled g f u)) x) =
      ∫ x, Wedge.work φ (readout (canonical g) (labelled g f id)) x := by
    apply integral_congr_ae
    filter_upwards [h] with x hx
    by_cases ht : x ∈ tsupport φ
    · simp only [Wedge.work,readout,labelled,hx (hs ht),canonical,select,id]
    simp [Wedge.work,dx,fderiv_of_not_mem_tsupport ℝ ht]
  rw [he] at a
  exact add_left_cancel (a.trans b.symm)

end Kasumi.Impact.Atlas.Surface
#print axioms Kasumi.Impact.Atlas.Surface.canonical_area
#print axioms Kasumi.Impact.Atlas.Surface.recombine
