import medium_ann_axial_motion

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Set

open Filter
open scoped Topology

variable {b t L A ρs G y : ℝ}

/-- A nonuniform elastic shear supported by the outer traction γ. The
velocity is independent of the label, so the axial viscous shear vanishes. -/
structure AxialPoint (b t L A ρs G γ y : ℝ) : Prop where
  motion : HasDerivAt (fun u => axialShift b u L A ρs G γ y) (axialSpeed t A ρs γ) t
  gradient : HasDerivAt (axialShift b t L A ρs G γ) (γ/(G*A)*(y-L)/(b^2+2*y)) y
  stationary : HasDerivAt (fun u => axialStorage b u L A ρs G γ y) 0 t
  momentum : HasDerivAt (fun v => radius b t v * axialShear b t L A ρs G γ v)
    (ρs * deriv (fun u => axialSpeed u A ρs γ) t) y
  work :
    HasDerivAt (fun v => radius b t v * axialShear b t L A ρs G γ v * axialSpeed t A ρs γ)
      (deriv (fun u => ρs * (axialSpeed u A ρs γ)^2/2 + axialStorage b u L A ρs G γ y) t) y

structure AxialLaws (b t L A ρs G β s : ℝ) : Prop where
  acceleration : HasDerivAt (fun u => axialSpeed u A ρs (β*s)) (β*s/(ρs*A)) t
  solid : ∀ y ∈ Icc L (L+A), AxialPoint b t L A ρs G (β*s) y
  bond : axialShear b t L A ρs G (β*s) L = 0
  traction : radius b t (L+A) * axialShear b t L A ρs G (β*s) (L+A) = β*s
  power : deriv (fun u => ρs * A * (axialSpeed u A ρs (β*s))^2/2) t + β*s^2 =
    β*s*(axialSpeed t A ρs (β*s)+s)

theorem axial_point (hb : 0 < b) (ht : 0 < t) (hL : 0 < L) (hA : 0 < A)
    (hρ : 0 < ρs) (hG : 0 < G) (hy : L ≤ y) (γ : ℝ) : AxialPoint b t L A ρs G γ y := by
  have hp := lt_of_lt_of_le hL hy
  have hu := axial_accel t A ρs γ
  have hs := axial_stationary hb hL hA hG hp.le t ρs γ
  have hd : HasDerivAt (fun v => radius b t v * axialShear b t L A ρs G γ v)
      (ρs * deriv (fun u => axialSpeed u A ρs γ) t) y := by
    rw [hu.deriv]
    refine ((((hasDerivAt_id' y).sub_const L).const_mul (γ/A)).congr_deriv ?_).congr_of_eventuallyEq ?_
    · field_simp
      ring
    · filter_upwards [Ioi_mem_nhds hp] with v hv
      exact axial_traction hb ht hL hG hA (le_of_lt hv) ρs γ
  refine ⟨axial_time b t L A ρs G γ y,axial_gradient hb hL hA hG hp.le t ρs γ,hs,hd,?_⟩
  refine (hd.mul_const (axialSpeed t A ρs γ)).congr_deriv ?_
  have hk := ((((hu.pow 2).const_mul ρs).div_const 2).add hs).deriv
  refine Eq.trans ?_ hk.symm
  rw [hu.deriv]
  norm_num
  ring

theorem axial_laws (hb : 0 < b) (ht : 0 < t) (hL : 0 < L) (hA : 0 < A)
    (hρ : 0 < ρs) (hG : 0 < G) (β s : ℝ) : AxialLaws b t L A ρs G β s := by
  have hu := axial_accel t A ρs (β*s)
  refine ⟨hu,fun _ hy => axial_point hb ht hL hA hρ hG hy.1 (β*s),?_,?_,?_⟩
  · have he := axial_traction hb ht hL hG hA hL.le ρs (β*s)
    rw [sub_self,mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (radius_pos hb ht hL.le).ne'
  · rw [axial_traction hb ht hL hG hA (by positivity)]
    field_simp
  · have hk := (((hu.pow 2).const_mul (ρs*A)).div_const 2).deriv
    simp only [hk,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    field_simp
    ring

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.axial_point
#print axioms Kasumi.FreeBoundary.Medium.Annulus.axial_laws
