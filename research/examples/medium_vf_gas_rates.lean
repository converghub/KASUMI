import medium_vf_gas_base

/-! Classical derivatives at fixed Cartesian coordinates, with no restriction
on the distance to the axis. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial

variable {c : ℝ}

theorem gas_label_rate (hc : 0 < c) (t X Y Z : ℝ) :
    GasRate (gasLabel c) t X Y Z (-(2*c*t)*label c t X Y/scale c t)
      (X/scale c t) (Y/scale c t) := by
  have hs := scale_pos hc t
  refine ⟨?_,?_,?_,hasDerivAt_const Z _⟩
  · refine ((hasDerivAt_const t (X^2+Y^2)).div
      ((gas_scale_rate c t).const_mul 2) (by change 2*scale c t ≠ 0; positivity)).congr_deriv ?_
    unfold label
    field_simp
    ring
  · refine ((((hasDerivAt_id' X).pow 2).add_const (Y^2)).div_const (2*scale c t)).congr_deriv ?_
    norm_num
    ring
  · refine ((((hasDerivAt_id' Y).pow 2).const_add (X^2)).div_const (2*scale c t)).congr_deriv ?_
    norm_num
    ring

theorem gas_rho_rate (hc : 0 < c) (t X Y Z : ℝ) :
    GasRate (gasRho c) t X Y Z (-(2*c*t)/(scale c t)^2) 0 0 := by
  refine ⟨?_,hasDerivAt_const X _,hasDerivAt_const Y _,hasDerivAt_const Z _⟩
  refine ((hasDerivAt_const t 1).div (gas_scale_rate c t) (scale_pos hc t).ne').congr_deriv ?_
  ring

theorem gas_component_time (hc : 0 < c) (t R : ℝ) :
    HasDerivAt (fun s => c*s*R/scale c s)
      ((c*R*scale c t - c*t*R*(2*c*t))/(scale c t)^2) t := by
  refine ((((hasDerivAt_id' t).const_mul c).mul_const R).div
    (gas_scale_rate c t) (scale_pos hc t).ne').congr_deriv ?_
  ring

theorem gas_u_rate (hc : 0 < c) (t X Y Z : ℝ) :
    GasRate (gasU c) t X Y Z ((c*X*scale c t - c*t*X*(2*c*t))/(scale c t)^2)
      (c*t/scale c t) 0 := by
  refine ⟨gas_component_time hc t X,?_,hasDerivAt_const Y _,hasDerivAt_const Z _⟩
  exact (((hasDerivAt_id' X).const_mul (c*t)).div_const (scale c t)).congr_deriv (by ring)

theorem gas_v_rate (hc : 0 < c) (t X Y Z : ℝ) :
    GasRate (gasV c) t X Y Z ((c*Y*scale c t - c*t*Y*(2*c*t))/(scale c t)^2)
      0 (c*t/scale c t) := by
  refine ⟨gas_component_time hc t Y,hasDerivAt_const X _,?_,hasDerivAt_const Z _⟩
  exact (((hasDerivAt_id' Y).const_mul (c*t)).div_const (scale c t)).congr_deriv (by ring)

theorem gas_w_rate (hc : 0 < c) {F : ℝ → ℝ} (hF : Differentiable ℝ F) (t X Y Z : ℝ) :
    GasRate (gasW c F) t X Y Z
      (deriv F (label c t X Y)*(-(2*c*t)*label c t X Y/scale c t))
      (deriv F (label c t X Y)*(X/scale c t)) (deriv F (label c t X Y)*(Y/scale c t)) := by
  have hl := gas_label_rate hc t X Y Z
  have hf := (hF (label c t X Y)).hasDerivAt
  exact ⟨hf.comp t hl.time,hf.comp X hl.first,hf.comp Y hl.second,hasDerivAt_const Z _⟩

theorem gas_e_rate (hc : 0 < c) (a κ t X Y Z : ℝ) :
    GasRate (gasE c a κ) t X Y Z
      (((-c*(-(2*c*t)*label c t X Y/scale c t) + 4*κ*c^2*t^2)*scale c t -
        invariant c a κ t (label c t X Y)*(2*c*t))/(scale c t)^2)
      (-c*X/(scale c t)^2) (-c*Y/(scale c t)^2) := by
  have hs := scale_pos hc t
  have hl := gas_label_rate hc t X Y Z
  refine ⟨?_,?_,?_,hasDerivAt_const Z _⟩
  · have h₁ := (hl.time.const_mul c).const_sub a
    have h₂ := (((hasDerivAt_id' t).pow 3).const_mul (4*κ*c^2)).div_const 3
    refine ((h₁.add h₂).div (gas_scale_rate c t) hs.ne').congr_deriv ?_
    unfold gasLabel invariant
    norm_num
    ring
  · refine ((((hl.first.const_mul c).const_sub a).add_const
      (4*κ*c^2*t^3/3)).div_const (scale c t)).congr_deriv ?_
    simp only [div_eq_mul_inv, ← inv_pow]
    ring
  · refine ((((hl.second.const_mul c).const_sub a).add_const
      (4*κ*c^2*t^3/3)).div_const (scale c t)).congr_deriv ?_
    simp only [div_eq_mul_inv, ← inv_pow]
    ring

theorem gas_traction_rate (hc : 0 < c) (a κ t X Y Z : ℝ) :
    ∃ τ, GasRate (gasTraction c a κ) t X Y Z τ
      (-c*X/(scale c t)^3) (-c*Y/(scale c t)^3) := by
  have hs := scale_pos hc t
  have hl := gas_label_rate hc t X Y Z
  have h₁ := (hl.time.const_mul c).const_sub a
  have h₂ := (((hasDerivAt_id' t).pow 3).const_mul (4*κ*c^2)).div_const 3
  have h₃ := ((hasDerivAt_id' t).const_mul (2*c)).const_mul κ
  have hp := (h₁.add h₂).div ((gas_scale_rate c t).pow 2) (pow_ne_zero 2 hs.ne')
  refine ⟨_,hp.sub (h₃.div (gas_scale_rate c t) hs.ne'),?_,?_,hasDerivAt_const Z _⟩
  · refine (((((hl.first.const_mul c).const_sub a).add_const (4*κ*c^2*t^3/3)).div_const
      ((scale c t)^2)).sub_const (κ*(2*c*t)/scale c t)).congr_deriv ?_
    simp only [div_eq_mul_inv, ← inv_pow]
    ring
  · refine (((((hl.second.const_mul c).const_sub a).add_const (4*κ*c^2*t^3/3)).div_const
      ((scale c t)^2)).sub_const (κ*(2*c*t)/scale c t)).congr_deriv ?_
    simp only [div_eq_mul_inv, ← inv_pow]
    ring

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial
end

#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_label_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_rho_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_component_time
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_u_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_v_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_w_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_e_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_traction_rate
