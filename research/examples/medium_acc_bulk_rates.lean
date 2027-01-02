import medium_acc_bulk_laws
import medium_acc_state

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Driven
open Reaction Wave Filter
open scoped Topology

def densityField (R : ℝ → ℝ) (t x : ℝ) := t^2 * R (x/t^2)

def axialField (V : ℝ → ℝ) (t x : ℝ) := t * V (x/t^2)

def labelField (R V : ℝ → ℝ) (t x : ℝ) :=
  t^4 * R (x/t^2) * (V (x/t^2)-2*(x/t^2))

def shearField (R V : ℝ → ℝ) (F : Profile) (z t x : ℝ) :=
  F (labelField R V t x,z)

theorem similarity_rates {K : ℝ} {R V : ℝ → ℝ} {F : Profile} {t x : ℝ}
    (hF : ContDiff ℝ 1 F) (ht : 0 < t) (h : LayerAt K R V (x/t^2)) (z : ℝ) :
    ∃ rt rx ut ux wt, EulerRates K (densityField R) (axialField V) (shearField R V F z)
      t x rt rx ut ux wt
      (-4*t^2*R (x/t^2)*deriv (fun s => F (s,z)) (labelField R V t x)) := by
  let ξ := x/t^2
  obtain ⟨_,r,v,hr,hv,hm,hu⟩ := h
  have he : HasDerivAt (fun s => x/s^2) (-2*ξ/t) t := by
    apply ((hasDerivAt_const t x).div ((hasDerivAt_id' t).pow 2)
      (pow_ne_zero _ ht.ne')).congr_deriv
    unfold ξ
    norm_num
    field_simp
    ring
  have hf : HasDerivAt (fun s => s/t^2) (1/t^2) x :=
    (hasDerivAt_id' x).div_const _
  have hg : HasDerivAt (fun s => R s * (V s-2*s)) (-4*R ξ) ξ := by
    apply (hr.mul (hv.sub ((hasDerivAt_id' ξ).const_mul 2))).congr_deriv
    unfold ξ
    linear_combination hm
  have hl : HasDerivAt (fun s => labelField R V s x) (4*t^3*R ξ*V ξ) t := by
    have he' := (((hasDerivAt_id' t).pow 4).mul (hg.comp t he))
    refine (he'.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [Function.comp_apply]
      change (4:ℕ)*t^(4-1:ℕ)*1*(R ξ * (V ξ-2*ξ)) +
        t^4*(-4*R ξ*(-2*ξ/t)) = _
      norm_num
      field_simp
      ring
    · exact Filter.Eventually.of_forall fun s => mul_assoc _ _ _
  have hj : HasDerivAt (labelField R V t) (-4*t^2*R ξ) x := by
    refine (((hg.comp x hf).const_mul (t^4)).congr_deriv ?_).congr_of_eventuallyEq ?_
    · field_simp
      ring
    · exact Filter.Eventually.of_forall fun s => mul_assoc _ _ _
  have hc : ContDiff ℝ 1 (fun s => F (s,z)) :=
    hF.comp (contDiff_id.prodMk contDiff_const)
  have hd := (hc.differentiable (by norm_num) (labelField R V t x)).hasDerivAt
  have hdt := hd.comp t hl
  have hdx := hd.comp x hj
  refine ⟨2*t*R ξ-2*t*ξ*r,r,V ξ-2*ξ*v,v/t,
    deriv (fun s => F (s,z)) (labelField R V t x)*(4*t^3*R ξ*V ξ),
    ?_,?_,?_,?_,hdt,hdx.congr_deriv (mul_comm _ _),?_,?_,?_⟩
  · apply (((hasDerivAt_id' t).pow 2).mul (hr.comp t he)).congr_deriv
    simp only [Function.comp_apply]
    change (2:ℕ)*t^(2-1:ℕ)*1*R ξ + t^2*(r*(-2*ξ/t)) = _
    norm_num
    field_simp
    ring
  · apply ((hr.comp x hf).const_mul (t^2)).congr_deriv
    field_simp
  · apply ((hasDerivAt_id' t).mul (hv.comp t he)).congr_deriv
    change 1 * V ξ + t * (v * (-2*ξ/t)) = _
    field_simp
    ring
  · apply ((hv.comp x hf).const_mul t).congr_deriv
    field_simp
    ring
  · change _ + t * V ξ * r + t^2*R ξ*(v/t) = _
    rw [show t^2*R ξ*(v/t) = t*R ξ*v by field_simp; ring]
    unfold ξ
    linear_combination t * hm
  · change _ + t * V ξ * (v/t) + K*r = _
    rw [show t*V ξ*(v/t) = V ξ*v by field_simp; ring]
    unfold ξ
    linear_combination hu
  · unfold axialField ξ
    ring

end Kasumi.FreeBoundary.Medium.Driven
end
#print axioms Kasumi.FreeBoundary.Medium.Driven.similarity_rates
