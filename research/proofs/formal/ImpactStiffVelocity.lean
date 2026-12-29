import ImpactStiffResidual

/-! Relative growth of the post-impact state at a fixed reflected pressure
change. On the two branches the useful velocity comparisons have opposite
weights. They allow the second interface to cross from a reflected shock
to a release without differentiating at the transition. -/
noncomputable section
namespace Kasumi.Impact.Echo

variable (R : Fluid) {x y q : ℝ}

theorem stiff_density_growth (hx : 0 ≤ x) (h : x ≤ y) :
    x*R.r y ≤ y*R.r x := by
  have hy := hx.trans h
  have hm : x*R.K y ≤ y*R.K x := by
    unfold Fluid.K
    linarith only [mul_le_mul_of_nonneg_right h R.A_pos.le]
  have hd : R.K x-x ≤ R.K y-y := by
    unfold Fluid.K
    linarith only [mul_nonneg (sub_nonneg.mpr R.B_gt.le) (sub_nonneg.mpr h)]
  rw [Fluid.r,Fluid.r,←mul_div_assoc,←mul_div_assoc]
  exact (div_le_div_of_nonneg_right hm (sub_pos.mpr (R.K_gt hy)).le).trans
    (div_le_div_of_nonneg_left (mul_nonneg hy (R.K_pos hx).le) (sub_pos.mpr (R.K_gt hx)) hd)

theorem stiff_modulus_growth (hx : 0 ≤ x) (h : x ≤ y) (hq : 0 ≤ q) :
    x*(R.post y (hx.trans h)).K q ≤ y*(R.post x hx).K q := by
  rw [Fluid.K,Fluid.K,Fluid.A,Fluid.A,R.post_P,R.post_P]
  change x*(R.g.γ*(R.P+y)+R.B*q) ≤ y*(R.g.γ*(R.P+x)+R.B*q)
  have hp : 0 < R.g.γ*R.P+R.B*q := R.K_pos hq
  linarith only [mul_le_mul_of_nonneg_right h hp.le]

theorem stiff_impedance_growth (hx : 0 ≤ x) (h : x ≤ y) (hq : 0 ≤ q) :
    x*(R.post y (hx.trans h)).Z q ≤ y*(R.post x hx).Z q := by
  have hy := hx.trans h
  rw [←sq_le_sq₀ (mul_nonneg hx ((R.post y hy).Z_pos hq).le)
    (mul_nonneg hy ((R.post x hx).Z_pos hq).le),mul_pow,mul_pow,
    Fluid.Z_sq _ hq,Fluid.Z_sq _ hq]
  have hm := mul_le_mul (stiff_density_growth R hx h) (stiff_modulus_growth R hx h hq)
    (mul_nonneg hx ((R.post y hy).K_pos hq).le) (mul_nonneg hy (R.r_pos hx).le)
  change x^2*(R.ρ*R.r y*(R.post y hy).K q) ≤ y^2*(R.ρ*R.r x*(R.post x hx).K q)
  linarith only [mul_le_mul_of_nonneg_left hm R.density.le]

theorem stiff_sound_growth (hx : 0 ≤ x) (h : x ≤ y) :
    x*(R.post y (hx.trans h)).c ≤ y*(R.post x hx).c := by
  have hy := hx.trans h
  have hm : x*(R.P+y) ≤ y*(R.P+x) := by
    linarith only [mul_le_mul_of_nonneg_right h R.P_pos.le]
  have ht : x*R.level y ≤ y*R.level x := by
    rw [Fluid.level,Fluid.level,←mul_div_assoc,←mul_div_assoc]
    exact (div_le_div_of_nonneg_right hm (R.r_pos hy).le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hy (add_pos_of_pos_of_nonneg R.P_pos hx).le)
        (R.r_pos hx) (density_ratio_le R hx h))
  rw [←sq_le_sq₀ (mul_nonneg hx (R.post y hy).c_pos.le)
    (mul_nonneg hy (R.post x hx).c_pos.le),mul_pow,mul_pow,sound_level,sound_level]
  have hp := div_pos (zero_lt_one.trans R.g.exponent) R.density
  have hw := mul_le_mul h ht (mul_nonneg hx (R.level_pos hy).le) hy
  linarith only [mul_le_mul_of_nonneg_left hw hp.le]

theorem stiff_compression_growth (hx : 0 ≤ x) (h : x ≤ y) (hq : x ≤ q) :
    x*(R.post x hx).curve (q-x) ≤ y*(R.post y (hx.trans h)).curve (q-x) := by
  have hp := sub_nonneg.mpr hq
  rw [Fluid.curve_compress _ hp,Fluid.curve_compress _ hp,Fluid.v,Fluid.v,
    ←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ (Fluid.Z_pos _ hp) (Fluid.Z_pos _ hp)]
  linarith only [mul_le_mul_of_nonneg_right (stiff_impedance_growth R hx h hp) hp]

theorem stiff_expansion_growth (hx : 0 ≤ x) (h : x ≤ y) (hp : 0 ≤ q) (hq : q ≤ x) :
    y*(R.post x hx).curve (q-x) ≤ x*(R.post y (hx.trans h)).curve (q-x) := by
  have hy := hx.trans h
  have ht := sub_nonpos.mpr hq
  have hl : 0 < 1+(q-x)/(R.post x hx).P := by
    rw [post_fraction]
    exact div_pos (add_pos_of_pos_of_nonneg R.P_pos hp) (add_pos_of_pos_of_nonneg R.P_pos hx)
  have hm : 1+(q-x)/(R.post x hx).P ≤ 1+(q-x)/(R.post y hy).P := by
    rw [add_le_add_iff_left,div_le_div_iff₀ (Fluid.P_pos _) (Fluid.P_pos _),R.post_P,R.post_P]
    exact mul_le_mul_of_nonpos_left (add_le_add_left h _) ht
  have hv := Real.rpow_le_rpow hl.le hm R.expansion_pos.le
  have hu := Real.rpow_le_one (hl.trans_le hm).le
    (le_of_sub_nonpos (by rw [add_sub_cancel_left]; exact
      div_nonpos_of_nonpos_of_nonneg ht (R.post y hy).P_pos.le)) R.expansion_pos.le
  have he := sub_pos.mpr R.g.exponent
  rw [Fluid.curve_expand _ ht,Fluid.curve_expand _ ht,Fluid.rarefy,Fluid.rarefy,
    ←mul_assoc,←mul_assoc]
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_right hv 1)
    (mul_nonneg hy (div_pos (mul_pos zero_lt_two (R.post x hx).c_pos) he).le)).trans ?_
  refine mul_le_mul_of_nonpos_right ?_ (sub_nonpos.mpr hu)
  rw [←mul_div_assoc,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ he.le
  linarith only [stiff_sound_growth R hx h]

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.stiff_density_growth
#print axioms Kasumi.Impact.Echo.stiff_modulus_growth
#print axioms Kasumi.Impact.Echo.stiff_impedance_growth
#print axioms Kasumi.Impact.Echo.stiff_sound_growth
#print axioms Kasumi.Impact.Echo.stiff_compression_growth
#print axioms Kasumi.Impact.Echo.stiff_expansion_growth
