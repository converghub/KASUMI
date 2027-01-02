import medium_vf_gas_balance

/-! A three-component compressible flow with arbitrary axial shear,
bulk dissipation and ratio of specific heats two. Spatial statements
include the axis and the moving boundary, using the interior formulas. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial

variable {c : ℝ} {F : ℝ → ℝ}

theorem gas_divergence (hc : 0 < c) (F : ℝ → ℝ) (t X Y Z : ℝ) :
    gasDiv c F t X Y Z = 2*c*t / scale c t := by
  have hz : HasDerivAt (gasW c F t X Y) 0 Z := hasDerivAt_const Z _
  rw [gasDiv,dX,dY,dZ,(gas_u_rate hc t X Y Z).first.deriv,
    (gas_v_rate hc t X Y Z).second.deriv,hz.deriv]
  ring

theorem gas_heat_integral (hc : 0 < c) (F : ℝ → ℝ) (κ t Z : ℝ) :
    (∫ r in (0:ℝ)..Real.sqrt (scale c t), r * (κ * (gasDiv c F t r 0 Z)^2)) =
      κ * (2*c*t)^2 / (2*scale c t) := by
  let k := κ * (2*c*t / scale c t)^2
  have hd (r : ℝ) (_ : r ∈ Set.uIcc (0:ℝ) (Real.sqrt (scale c t))) :
      HasDerivAt (fun s => s^2/2*k) (r*k) r := by
    refine ((((hasDerivAt_id' r).pow 2).div_const 2).mul_const k).congr_deriv ?_
    norm_num
  have hct : Continuous (fun r : ℝ => r*k) := continuous_id.mul continuous_const
  simp_rw [gas_divergence hc]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hct.intervalIntegrable _ _),
    Real.sq_sqrt (scale_pos hc t).le]
  simpa [k] using gas_heating hc κ t

theorem gas_curl (hc : 0 < c) (hF : Differentiable ℝ F) (t X Y Z : ℝ) :
    gasCurl c F t X Y Z =
      (deriv F (label c t X Y)*(Y/scale c t),-(deriv F (label c t X Y)*(X/scale c t)),0) := by
  have hu := gas_u_rate hc t X Y Z
  have hv := gas_v_rate hc t X Y Z
  have hw := gas_w_rate hc hF t X Y Z
  simp only [gasCurl,dX,dY,dZ,hw.second.deriv,hv.axis.deriv,hu.axis.deriv,hw.first.deriv,
    hv.first.deriv,hu.second.deriv,sub_zero,zero_sub]

theorem gas_curl_ne (hc : 0 < c) (hF : Differentiable ℝ F) {t X Y : ℝ}
    (hr : 0 < X^2 + Y^2) (hf : deriv F (label c t X Y) ≠ 0) (Z : ℝ) :
    gasCurl c F t X Y Z ≠ (0,0,0) := by
  rw [gas_curl hc hF]
  intro h
  have hs := (scale_pos hc t).ne'
  have hy := (div_eq_zero_iff.mp ((mul_eq_zero.mp (Prod.mk.inj h).1).resolve_left hf)).resolve_right hs
  have hx := (div_eq_zero_iff.mp ((mul_eq_zero.mp
    (neg_eq_zero.mp (Prod.mk.inj (Prod.mk.inj h).2).1)).resolve_left hf)).resolve_right hs
  simp [hx,hy] at hr

theorem gas_transport (hc : 0 < c) (t X Y Z : ℝ) : Dt c (gasLabel c) t X Y Z = 0 := by
  have hs := scale_pos hc t
  rw [material_rate (gas_label_rate hc t X Y Z)]
  unfold label gasU gasV
  field_simp
  ring

theorem gas_laws (hc : 0 < c) (hF : Differentiable ℝ F) (a κ t X Y Z : ℝ) :
    GasLaws c a κ F t X Y Z := by
  have hs := scale_pos hc t
  obtain ⟨_,hp⟩ := gas_traction_rate hc a κ t X Y Z
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [material_rate (gas_rho_rate hc t X Y Z),gas_divergence hc]
    unfold gasRho
    simp only [div_eq_mul_inv, ← inv_pow]
    ring
  · rw [material_rate (gas_u_rate hc t X Y Z),dX,hp.first.deriv]
    unfold gasU gasRho
    field_simp
    unfold scale
    ring
  · rw [material_rate (gas_v_rate hc t X Y Z),dY,hp.second.deriv]
    unfold gasV gasRho
    field_simp
    unfold scale
    ring
  · have hl := gas_transport hc t X Y Z
    rw [material_rate (gas_label_rate hc t X Y Z)] at hl
    rw [material_rate (gas_w_rate hc hF t X Y Z)]
    linear_combination deriv F (label c t X Y) * hl
  · rw [material_rate (gas_e_rate hc a κ t X Y Z),gas_divergence hc]
    unfold gasTraction effective gasRho gasU gasV
    generalize invariant c a κ t (label c t X Y) = K
    unfold label
    field_simp
    ring

structure GasPoint (c a κ : ℝ) (F : ℝ → ℝ) (t X Y Z : ℝ) : Prop
    extends GasLaws c a κ F t X Y Z where
  reference : label c t X Y ∈ Set.Icc (0:ℝ) (1/2)
  positive : 0 < gasRho c t X Y Z ∧ 0 < gasE c a κ t X Y Z ∧ 0 < gasP c a κ t X Y Z
  state : gasP c a κ t X Y Z = gasRho c t X Y Z * gasE c a κ t X Y Z
  stress : gasTraction c a κ t X Y Z = gasP c a κ t X Y Z - κ * gasDiv c F t X Y Z
  transport : Dt c (gasLabel c) t X Y Z = 0
  divergence : gasDiv c F t X Y Z = 2*c*t / scale c t
  curl : gasCurl c F t X Y Z =
    (deriv F (label c t X Y)*(Y/scale c t),-(deriv F (label c t X Y)*(X/scale c t)),0)
  momentumZ : gasRho c t X Y Z * Dt c (gasW c F) t X Y Z = -dZ (gasTraction c a κ) t X Y Z
  heat : gasRho c t X Y Z * Dt c (gasE c a κ) t X Y Z +
    gasP c a κ t X Y Z * gasDiv c F t X Y Z = κ * (gasDiv c F t X Y Z)^2
  nonnegative : 0 ≤ κ * (gasDiv c F t X Y Z)^2
  conservation : GasConservation c a κ F t X Y Z

theorem gas_point_on {c a κ : ℝ} {F : ℝ → ℝ} (hc : 0 < c) (hk : 0 ≤ κ)
    (hF : Differentiable ℝ F) {t X Y : ℝ} (ha : c/2 < a+4*κ*c^2*t^3/3) (hxy : X^2 + Y^2 ≤ scale c t) (Z : ℝ) :
    GasPoint c a κ F t X Y Z := by
  have hs := scale_pos hc t
  have hx : label c t X Y ∈ Set.Icc (0:ℝ) (1/2) := by
    unfold label
    exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith only [hxy])⟩
  have hi : 0 < invariant c a κ t (label c t X Y) := by
    unfold invariant
    linarith only [ha,mul_le_mul_of_nonneg_left hx.2 hc.le]
  have h := gas_laws hc hF a κ t X Y Z
  obtain ⟨_,hp⟩ := gas_traction_rate hc a κ t X Y Z
  have hs' : gasTraction c a κ t X Y Z = gasP c a κ t X Y Z - κ * gasDiv c F t X Y Z := by
    rw [gas_divergence hc,gasTraction,effective,gasP,mul_div_assoc]
  refine ⟨h,hx,?_,?_,hs',gas_transport hc t X Y Z,gas_divergence hc F t X Y Z,
    gas_curl hc hF t X Y Z,?_,?_,by positivity,?_⟩
  · unfold gasRho gasE gasP
    exact ⟨by positivity,by positivity,by positivity⟩
  · unfold gasP gasRho gasE
    simp only [div_eq_mul_inv, ← inv_pow]
    ring
  · rw [h.axial,dZ,hp.axis.deriv,mul_zero,neg_zero]
  · rw [h.internal,hs']
    ring
  · exact gas_conservation h (gas_rho_rate hc t X Y Z) (gas_u_rate hc t X Y Z)
      (gas_v_rate hc t X Y Z) (gas_w_rate hc hF t X Y Z) hp (gas_e_rate hc a κ t X Y Z)

theorem gas_point {c a κ : ℝ} {F : ℝ → ℝ} (hc : 0 < c) (ha : c/2 < a) (hk : 0 ≤ κ)
    (hF : Differentiable ℝ F) {t X Y : ℝ} (ht : 0 ≤ t) (hxy : X^2 + Y^2 ≤ scale c t) (Z : ℝ) :
    GasPoint c a κ F t X Y Z := by
  exact gas_point_on hc hk hF (ha.trans_le (le_add_of_nonneg_right (by positivity))) hxy Z

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial
end

#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_divergence
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_heat_integral
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_curl
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_curl_ne
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_transport
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_laws
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_point_on
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_point
