import traction_condition
import traction_family

/-! The two faces give independent tests of the initial velocity, including
profiles with zero derivative along the solid--liquid interface. -/
noncomputable section
namespace Kasumi.FreeBoundary.Traction
open Coupled hiding elastic
open Set MeasureTheory Filter Metric
open scoped Topology

variable {m : Motion} {c T : ℝ} {p : Vec}

theorem contact_patch (hp : p ∈ threePhase.region) (hy : p 1 = 0) :
    Patch threePhase (fun x => x 1) p :=
  ⟨hy,⟨1,one_pos,three_slab.lower.mono fun _ hx _ => hx⟩,three_core p hp hy,
    ⟨256,by norm_num,three_slab.band⟩⟩

theorem bottom_patch (hp : p ∈ threePhase.region) (hy : p 1 = -1) :
    Patch threePhase floorLevel p :=
  ⟨by simp [floorLevel,hy],⟨1,one_pos,floor_lower.mono fun _ hx _ => hx⟩,floor_core p hp hy,
    ⟨256,by norm_num,floor_band⟩⟩

theorem two_faces (hT : 0 < T) (h : Launch m threePhase c T) (x : Vec)
    (hx : x ∈ threePhase.region) (hy : x 1 = 0 ∨ x 1 = -1) :
    shearSpeed (m.vel 0) x = 0 := by
  let e : Vec := Pi.single 0 1
  have hd : fderiv ℝ (fun u : Vec => u 1) x =
      (ContinuousLinearMap.proj 1 : Vec →L[ℝ] ℝ) :=
    (ContinuousLinearMap.proj 1 : Vec →L[ℝ] ℝ).hasFDerivAt.fderiv
  rcases hy with hy|hy
  · have hf := tangent_condition h hT (contact_patch hx hy) (contDiff_apply ℝ ℝ 1) e
      (by simp [hd,e])
    unfold e at hf
    rw [flat_outer] at hf
    simpa only [firstStress,deviator,eye,show (0 : Axis) ≠ 1 by decide,if_false,
      mul_zero,sub_zero] using hf
  · have hl : fderiv ℝ floorLevel x = -(ContinuousLinearMap.proj 1 : Vec →L[ℝ] ℝ) := by
      exact ((ContinuousLinearMap.proj 1 : Vec →L[ℝ] ℝ).hasFDerivAt.const_sub (-1)).fderiv
    have hf := tangent_condition h hT (bottom_patch hx hy)
      (contDiff_const.sub (contDiff_apply ℝ ℝ 1)) e (by simp [hl,e])
    simpa [contract,outer,hl,e,Pi.single_apply,Fin.sum_univ_three,firstStress,deviator,
      eye,shearSpeed] using hf

end Kasumi.FreeBoundary.Traction
end
#print axioms Kasumi.FreeBoundary.Traction.contact_patch
#print axioms Kasumi.FreeBoundary.Traction.bottom_patch
#print axioms Kasumi.FreeBoundary.Traction.two_faces
