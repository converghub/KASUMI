import medium_vf_gas

/-! Cross-sectional energy and wall power per radian and unit axial length.
The label satisfies dx = ρ r dr. The axial shear contributes a constant
term to the total energy. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial
open Set

def gasTotal (c a κ : ℝ) (F : ℝ → ℝ) (t : ℝ) :=
  ∫ x in (0:ℝ)..(1/2), invariant c a κ t x / scale c t +
    c^2*t^2*x / scale c t + (F x)^2/2

def gasInternal (c a κ t : ℝ) :=
  ∫ x in (0:ℝ)..(1/2), invariant c a κ t x / scale c t

def gasCompression (c a κ t : ℝ) :=
  ∫ x in (0:ℝ)..(1/2), -(invariant c a κ t x / (scale c t)^2) * (2*c*t)

variable {c : ℝ} {F : ℝ → ℝ}

theorem gas_area_substitution (hc : 0 < c) {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    (∫ r in (0:ℝ)..Real.sqrt (scale c t), r * (1/scale c t) * g (label c t r 0)) =
      ∫ x in (0:ℝ)..(1/2), g x := by
  have hd (r) (_ : r ∈ uIcc (0:ℝ) (Real.sqrt (scale c t))) :
      HasDerivAt (fun s => label c t s 0) (r/scale c t) r :=
    (gas_label_rate hc t r 0 0).first
  have hv : Continuous (fun r : ℝ => r/scale c t) := continuous_id.div_const _
  have h := intervalIntegral.integral_comp_mul_deriv hd hv.continuousOn hg
  have hr : (Real.sqrt (scale c t))^2 + 0^2 = scale c t := by
    simp [Real.sq_sqrt (scale_pos hc t).le]
  have h₀ : label c t 0 0 = 0 := by simp [label]
  rw [h₀,(gas_wall hc 0 0 t hr).trace] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro r _
  simp only [Function.comp_apply]
  ring

theorem gas_radial_integral (hc : 0 < c) (hF : Continuous F) (a κ t Z : ℝ) :
    (∫ r in (0:ℝ)..Real.sqrt (scale c t), r * gasRho c t r 0 Z * gasEnergy c a κ F t r 0 Z) =
      gasTotal c a κ F t := by
  have hg : Continuous (fun x => invariant c a κ t x / scale c t +
      c^2*t^2*x / scale c t + (F x)^2/2) := by
    unfold invariant
    fun_prop
  rw [gasTotal,← gas_area_substitution hc hg t]
  apply intervalIntegral.integral_congr
  intro r _
  unfold gasEnergy gasRho gasE gasU gasV gasW
  generalize invariant c a κ t (label c t r 0) = k
  generalize F (label c t r 0) = w
  unfold label
  have := scale_pos hc t
  field_simp
  ring

theorem gas_radial_internal (hc : 0 < c) (a κ t Z : ℝ) :
    (∫ r in (0:ℝ)..Real.sqrt (scale c t), r * gasRho c t r 0 Z * gasE c a κ t r 0 Z) =
      gasInternal c a κ t := by
  exact gas_area_substitution hc (g := fun x => invariant c a κ t x / scale c t)
    (by unfold invariant; fun_prop) t

theorem gas_radial_compression (hc : 0 < c) (F : ℝ → ℝ) (a κ t Z : ℝ) :
    (∫ r in (0:ℝ)..Real.sqrt (scale c t), r * (-gasP c a κ t r 0 Z) * gasDiv c F t r 0 Z) =
      gasCompression c a κ t := by
  have hg : Continuous (fun x => -(invariant c a κ t x / (scale c t)^2) * (2*c*t)) := by
    unfold invariant
    fun_prop
  rw [gasCompression,← gas_area_substitution hc hg t]
  apply intervalIntegral.integral_congr
  intro r _
  simp only [gas_divergence hc,gasP]
  ring

theorem gas_affine_integral (A B : ℝ) {g : ℝ → ℝ} (h : ∀ x, g x = A + B*x) :
    (∫ x in (0:ℝ)..(1/2), g x) = A/2 + B/8 := by
  have hd (x) (_ : x ∈ uIcc (0:ℝ) (1/2)) :
      HasDerivAt (fun y => A*y + B*y^2/2) (A + B*x) x := by
    refine (((hasDerivAt_id' x).const_mul A).add
      ((((hasDerivAt_id' x).pow 2).const_mul B).div_const 2)).congr_deriv ?_
    norm_num
    ring
  have hct : Continuous (fun x : ℝ => A + B*x) := by fun_prop
  rw [funext h,intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hct.intervalIntegrable _ _)]
  ring

theorem gas_internal_value (c a κ t : ℝ) :
    gasInternal c a κ t = (a/2-c/8+2*κ*c^2*t^3/3) / scale c t := by
  unfold gasInternal
  rw [gas_affine_integral ((a+4*κ*c^2*t^3/3)/scale c t) (-c/scale c t)
    (g := fun x => invariant c a κ t x / scale c t) (by intro x; unfold invariant; ring)]
  ring

theorem gas_compression_value (c a κ t : ℝ) :
    gasCompression c a κ t = -(a/2-c/8+2*κ*c^2*t^3/3)*(2*c*t)/(scale c t)^2 := by
  unfold gasCompression
  rw [gas_affine_integral (-((a+4*κ*c^2*t^3/3)/(scale c t)^2)*(2*c*t))
    (c/(scale c t)^2*(2*c*t)) (g := fun x => -(invariant c a κ t x/(scale c t)^2)*(2*c*t))
    (by intro x; unfold invariant; ring)]
  ring

theorem gas_total_value (hF : Continuous F) (c a κ t : ℝ) :
    gasTotal c a κ F t = gasInternal c a κ t + c^2*t^2/8 / scale c t +
      (∫ x in (0:ℝ)..(1/2), (F x)^2/2) := by
  have hi : Continuous (fun x => invariant c a κ t x / scale c t) := by
    unfold invariant
    fun_prop
  have hr : Continuous (fun x : ℝ => c^2*t^2*x / scale c t) := by fun_prop
  have hw : Continuous (fun x => (F x)^2/2) := by fun_prop
  rw [gasTotal,intervalIntegral.integral_add ((hi.add hr).intervalIntegrable _ _)
    (hw.intervalIntegrable _ _),intervalIntegral.integral_add (hi.intervalIntegrable _ _)
    (hr.intervalIntegrable _ _),gas_affine_integral 0 (c^2*t^2/scale c t)
    (g := fun x => c^2*t^2*x / scale c t) (by intro x; ring),gasInternal]
  ring

theorem gas_internal_rate (hc : 0 < c) (a κ t : ℝ) :
    HasDerivAt (gasInternal c a κ)
      (gasCompression c a κ t + κ * (2*c*t)^2 / (2*scale c t)) t := by
  have hs := scale_pos hc t
  have hn := ((((hasDerivAt_id' t).pow 3).const_mul (2*κ*c^2)).div_const 3).const_add (a/2-c/8)
  refine ((hn.div (gas_scale_rate c t) hs.ne').congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [gas_compression_value]
    norm_num
    field_simp
    ring
  · exact Filter.Eventually.of_forall (gas_internal_value c a κ)

theorem gas_total_rate (hc : 0 < c) (hF : Continuous F) (a κ t : ℝ) :
    HasDerivAt (gasTotal c a κ F) (-(c*t) * effective c a κ t (1/2)) t := by
  have hs := scale_pos hc t
  have hr := ((((hasDerivAt_id' t).pow 2).const_mul (c^2)).div_const 8).div
    (gas_scale_rate c t) hs.ne'
  refine ((((gas_internal_rate hc a κ t).add hr).add_const
    (∫ x in (0:ℝ)..(1/2), (F x)^2/2)).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [gas_compression_value,effective,invariant]
    norm_num
    field_simp
    unfold scale
    ring
  · exact Filter.Eventually.of_forall (gas_total_value hF c a κ)

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial
end

#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_area_substitution
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_radial_integral
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_radial_internal
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_radial_compression
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_affine_integral
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_internal_value
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_compression_value
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_total_value
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_internal_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_total_rate
