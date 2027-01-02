import medium_ann_gas_laws
import medium_ann_base

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Wave Driven

def ringLabel (R V : ℝ → ℝ) (t x : ℝ) :=
  t^6 * (x/t^2) * R (x/t^2) * (V (x/t^2)-2*(x/t^2))

def driftField (R V : ℝ → ℝ) (F : Profile) (z t x : ℝ) :=
  F (ringLabel R V t x,z)

theorem ring_rates {K : ℝ} {R V : ℝ → ℝ} {F : Profile} {t x : ℝ}
    (hF : ContDiff ℝ 1 F) (ht : 0 < t) (h : Layer K R V (x/t^2)) (z : ℝ) :
    ∃ rt rx ut ux wt, TubeRates K (densityField R) (axialField V) (driftField R V F z)
      t x rt rx ut ux wt
      (-6*t^4*(x/t^2)*R (x/t^2)*deriv (fun s => F (s,z)) (ringLabel R V t x)) := by
  let ξ := x/t^2
  obtain ⟨hξ,_,r,v,hr,hv,hm,hu⟩ := h
  have hw : ξ*((V ξ-2*ξ)*r + R ξ*v + 2*R ξ) + R ξ*V ξ = 0 := by
    unfold ξ
    rw [hm]
    have hx : 0 < x := (div_pos_iff_of_pos_right (sq_pos_of_pos ht)).mp hξ
    field_simp
    ring
  have he : HasDerivAt (fun s => x/s^2) (-2*ξ/t) t := by
    apply ((hasDerivAt_const t x).div ((hasDerivAt_id' t).pow 2)
      (pow_ne_zero _ ht.ne')).congr_deriv
    unfold ξ
    norm_num
    field_simp
    ring
  have hf : HasDerivAt (fun s => s/t^2) (1/t^2) x :=
    (hasDerivAt_id' x).div_const _
  have hg : HasDerivAt (fun s => s * R s * (V s-2*s)) (-6*ξ*R ξ) ξ := by
    apply (((hasDerivAt_id' ξ).mul hr).mul (hv.sub ((hasDerivAt_id' ξ).const_mul 2))).congr_deriv
    unfold ξ at *
    linear_combination hw
  have hl : HasDerivAt (fun s => ringLabel R V s x) (6*t^5*ξ*R ξ*V ξ) t := by
    have he' := (((hasDerivAt_id' t).pow 6).mul (hg.comp t he))
    refine (he'.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [Function.comp_apply]
      change (6:ℕ)*t^(6-1:ℕ)*1*(ξ * R ξ * (V ξ-2*ξ)) +
        t^6*(-6*ξ*R ξ*(-2*ξ/t)) = _
      norm_num
      field_simp
      ring
    · exact Filter.Eventually.of_forall fun s => by simp only [ringLabel, Function.comp_apply]; ring
  have hj : HasDerivAt (ringLabel R V t) (-6*t^4*ξ*R ξ) x := by
    refine (((hg.comp x hf).const_mul (t^6)).congr_deriv ?_).congr_of_eventuallyEq ?_
    · field_simp
      ring
    · exact Filter.Eventually.of_forall fun s => by simp only [ringLabel, Function.comp_apply]; ring
  have hc : ContDiff ℝ 1 (fun s => F (s,z)) :=
    hF.comp (contDiff_id.prodMk contDiff_const)
  have hd := (hc.differentiable (by norm_num) (ringLabel R V t x)).hasDerivAt
  have hdt := hd.comp t hl
  have hdx := hd.comp x hj
  refine ⟨2*t*R ξ-2*t*ξ*r,r,V ξ-2*ξ*v,v/t,
    deriv (fun s => F (s,z)) (ringLabel R V t x)*(6*t^5*ξ*R ξ*V ξ),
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
  · change x*(_ + t * V ξ * r + t^2*R ξ*(v/t)) + t^2*R ξ*(t*V ξ) = 0
    have hx : x = ξ*t^2 := (div_mul_cancel₀ x (pow_ne_zero 2 ht.ne')).symm
    rw [show t^2*R ξ*(v/t) = t*R ξ*v by field_simp; ring,hx]
    linear_combination t^3 * hw
  · change _ + t * V ξ * (v/t) + K*r = _
    rw [show t*V ξ*(v/t) = V ξ*v by field_simp; ring]
    unfold ξ
    linear_combination hu
  · unfold axialField ξ
    ring

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.ring_rates
