import ImpactShapeWeak

/-! The other end of the secant range. A fixed upper bound on the
exponent and the moving formal compression cap lead to different
limits of the optimal forward Lipschitz constant divided by (r-1)^3. -/
noncomputable section
namespace Kasumi.Impact.Shape
open Set Filter Real
open scoped Topology

variable {g h r G : ℝ}

/-- Exponent derivative at an ordinary point of the branch. -/
def U (g r : ℝ) : ℝ :=
  ((r-1)*(1+r^g) - ((g+1)-(g-1)*r)*r^g*log r - (2*g-1)*F g r)/(g*(g-1))

theorem exponent_deriv (hr : 1 < r) (hg : 1 < g) :
    HasDerivAt (fun x => F x r) (U g r) g := by
  have h := hasDerivAt_id' g
  have h₀ := zero_lt_one.trans hr
  have hg₀ := zero_lt_one.trans hg
  have hg₁ := sub_pos.mpr hg
  have hp : HasDerivAt (fun x : ℝ => r^x) (r^g*log r) g := by
    simpa only [Real.rpow_def_of_pos h₀,mul_one] using (h.const_mul (log r)).exp
  have hn := (((h.add_const 1).mul_const r).sub (h.sub_const 1)).sub
    (((h.add_const 1).sub ((h.sub_const 1).mul_const r)).mul hp)
  convert hn.div (h.mul (h.sub_const 1)) (mul_ne_zero hg₀.ne' hg₁.ne') using 1
  rw [U,F]
  field_simp
  ring

theorem right_slope_limit (hr : 1 < r) (hg : 1 < g) :
    Tendsto (fun y => (F y r-F g r)/(y-g)) (𝓝[>] g) (𝓝 (U g r)) := by
  have h := exponent_deriv hr hg
  rw [hasDerivAt_iff_tendsto_slope,slope_fun_def_field] at h
  exact h.mono_left (nhdsGT_le_nhdsNE _)

theorem left_slope_limit (hr : 1 < r) (hg : 1 < g) :
    Tendsto (fun x => (F g r-F x r)/(g-x)) (𝓝[<] g) (𝓝 (U g r)) := by
  have h := exponent_deriv hr hg
  rw [hasDerivAt_iff_tendsto_slope,slope_fun_def_field] at h
  refine (h.mono_left (nhdsLT_le_nhdsNE _)).congr fun x => ?_
  rw [←neg_sub (F g r),←neg_sub g,neg_div_neg_eq]

theorem tangent_bounds (hr : 1 < r) (hg : 1 < g) (hgh : g < h) :
    U g r < (F h r-F g r)/(h-g) ∧ (F h r-F g r)/(h-g) < U h r := by
  obtain ⟨x,hgx,hxh⟩ := exists_between hgh
  have hx := hg.trans hgx
  have hh := hg.trans hgh
  have cv := strictConvex hr
  constructor
  · refine lt_of_le_of_lt (le_of_tendsto (right_slope_limit hr hg) ?_)
      (cv.secant_strict_mono_aux2 hg hh hgx hxh)
    filter_upwards [Ioo_mem_nhdsGT hgx] with y hy
    exact (cv.secant_strict_mono_aux2 hg hx hy.1 hy.2).le
  · refine lt_of_lt_of_le (cv.secant_strict_mono_aux3 hg hh hgx hxh)
      (ge_of_tendsto (left_slope_limit hr hh) ?_)
    filter_upwards [Ioo_mem_nhdsLT hxh] with y hy
    exact (cv.secant_strict_mono_aux3 hx hh hy.1 hy.2).le

theorem U_mono (hr : 1 < r) : StrictMonoOn (fun g => U g r) (Ioi 1) := by
  intro x hx y _ hxy
  obtain ⟨hl,hu⟩ := tangent_bounds hr hx hxy
  exact hl.trans hu

theorem L_lt_U (hr : 1 < r) (hg : 1 < g) : L r < U g r := by
  obtain ⟨x,hx,hxg⟩ := exists_between hg
  exact (slope_strict hr hx hxg).trans (tangent_bounds hr hx hxg).2

/-- Both open and closed upper endpoints have the same optimal bound. -/
theorem slope_lub {s : Set ℝ} (hr : 1 < r) (hG : 1 < G)
    (hs : Ioo 1 G ⊆ s) (hu : s ⊆ Ioc 1 G) : IsLUB (secants r s) (U G r) := by
  constructor
  · rintro _ ⟨x,hx,y,hy,hxy,rfl⟩
    exact (tangent_bounds hr (hu hx).1 hxy).2.le.trans
      ((U_mono hr).monotoneOn (hu hy).1 hG (hu hy).2)
  · intro m hm
    refine le_of_tendsto (left_slope_limit hr hG) ?_
    filter_upwards [Ioo_mem_nhdsLT hG] with x hx
    have hi : Tendsto (fun y : ℝ => y) (𝓝[<] G) (𝓝 G) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hf := (exponent_deriv hr hG).continuousAt.tendsto.comp hi
    refine le_of_tendsto ((hf.sub_const (F x r)).div (hi.sub_const x) (sub_pos.mpr hx.2).ne') ?_
    filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
    exact hm ⟨x,hs hx,y,hs ⟨hx.1.trans hy.1,hy.2⟩,hy.1,rfl⟩

theorem forward_strict (hr : 1 < r) (hg : 1 < g) (hgh : g < h) (hh : h ≤ G) :
    F h r-F g r < U G r * (h-g) := by
  have ht := hg.trans hgh
  exact (div_lt_iff₀ (sub_pos.mpr hgh)).mp ((tangent_bounds hr hg hgh).2.trans_le
    ((U_mono hr).monotoneOn ht (ht.trans_le hh) hh))

theorem forward_optimal {s : Set ℝ} (hr : 1 < r) (hG : 1 < G)
    (hs : Ioo 1 G ⊆ s) (hu : s ⊆ Ioc 1 G) :
    IsLeast {c : ℝ | ∀ x ∈ s, ∀ y ∈ s, |F y r-F x r| ≤ c * |y-x|} (U G r) := by
  constructor
  · intro x hx y hy
    have bound (a b : ℝ) (ha : a ∈ s) (hb : b ∈ s) (hab : a < b) :
        |F b r-F a r| ≤ U G r * |b-a| := by
      rw [abs_of_pos (sub_pos.mpr (strictMono hr (hu ha).1 (hu hb).1 hab)),
        abs_of_pos (sub_pos.mpr hab)]
      exact (forward_strict hr (hu ha).1 hab (hu hb).2).le
    rcases lt_trichotomy x y with hxy | hxy | hyx
    · exact bound x y hx hy hxy
    · simp [hxy]
    · rw [abs_sub_comm,abs_sub_comm y]
      exact bound y x hy hx hyx
  · intro c hc
    apply (slope_lub hr hG hs hu).2
    rintro _ ⟨x,hx,y,hy,hxy,rfl⟩
    have h := hc x hx y hy
    rw [abs_of_pos (sub_pos.mpr (strictMono hr (hu hx).1 (hu hy).1 hxy)),
      abs_of_pos (sub_pos.mpr hxy)] at h
    exact (div_le_iff₀ (sub_pos.mpr hxy)).mpr h

theorem cap_slope (hr : 1 < r) :
    U ((r+1)/(r-1)) r = (r-1)^3 * (r^((r+1)/(r-1))-r-2)/(2*(r+1)) := by
  have h := sub_pos.mpr hr
  have k : 0 < r+1 := by linarith
  have he : ((r+1)/(r-1)+1)-((r+1)/(r-1)-1)*r = 0 := by field_simp; ring
  rw [U,upper hr,he,zero_mul,zero_mul,show (r+1)/(r-1)-1 = 2/(r-1) by field_simp; ring]
  field_simp
  ring

theorem weak_U (hG : 1 < G) :
    Tendsto (fun r : ℝ => U G r/(r-1)^3) (𝓝[>] 1) (𝓝 (1/6)) := by
  have h : G < G+1 := lt_add_one _
  have hs := weak_secant hG h
  rw [add_sub_cancel_left] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' weak_L hs ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_le_div_of_nonneg_right (L_lt_U hx hG).le (pow_nonneg (sub_nonneg.mpr
      (show 1 < x from hx).le) 3)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have he := (tangent_bounds hx hG h).1
    rw [add_sub_cancel_left,div_one] at he
    exact div_le_div_of_nonneg_right he.le (pow_nonneg (sub_nonneg.mpr
      (show 1 < x from hx).le) 3)

theorem cap_power_limit :
    Tendsto (fun r : ℝ => r^((r+1)/(r-1))) (𝓝[>] 1) (𝓝 (exp 2)) := by
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := Real.hasDerivAt_log (x := 1) one_ne_zero
  rw [hasDerivAt_iff_tendsto_slope,slope_fun_def_field,Real.log_one,inv_one] at h
  have hl := (hi.add_const 1).mul (h.mono_left (nhdsGT_le_nhdsNE _))
  rw [show ((1:ℝ)+1)*1 = 2 by norm_num] at hl
  refine ((Real.continuous_exp.tendsto 2).comp hl).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Real.rpow_def_of_pos (zero_lt_one.trans (show 1 < x from hx)),Function.comp_apply,
    sub_zero]
  congr 1
  ring

theorem weak_cap :
    Tendsto (fun r : ℝ => U ((r+1)/(r-1)) r/(r-1)^3) (𝓝[>] 1)
      (𝓝 ((exp 2-3)/4)) := by
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hn := ((cap_power_limit.sub hi).sub_const 2).div
    ((hi.add_const 1).const_mul 2) (by norm_num)
  rw [show exp 2-1-2 = exp 2-3 by ring,show (2:ℝ)*(1+1)=4 by norm_num] at hn
  refine hn.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h : 1 < x := hx
  have hp := sub_pos.mpr h
  have h₁ : 0 < x+1 := by linarith
  rw [Pi.div_apply,cap_slope h]
  field_simp
  ring

/-- For a fixed exponent cap the ratio of optimal forward and lower
secant bounds converges to 1. -/
theorem fixed_ratio (hG : 1 < G) :
    Tendsto (fun r : ℝ => U G r/L r) (𝓝[>] 1) (𝓝 1) := by
  have h := (weak_U hG).div weak_L (by norm_num)
  rw [div_self (by norm_num)] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Pi.div_apply,div_div_div_cancel_right₀ (pow_ne_zero _ (sub_pos.mpr
    (show 1 < x from hx)).ne')]

/-- Uniformity over the entire moving interval has a different limit. -/
theorem cap_ratio :
    Tendsto (fun r : ℝ => U ((r+1)/(r-1)) r/L r) (𝓝[>] 1)
      (𝓝 (3/2*(exp 2-3))) := by
  have h := weak_cap.div weak_L (by norm_num)
  rw [show (exp 2-3)/4/(1/6) = 3/2*(exp 2-3) by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Pi.div_apply,div_div_div_cancel_right₀ (pow_ne_zero _ (sub_pos.mpr
    (show 1 < x from hx)).ne')]

theorem cap_ratio_gt : 1 < 3/2*(exp 2-3) := by
  have h := Real.add_one_lt_exp (one_ne_zero : (1:ℝ) ≠ 0)
  rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
  nlinarith

end Kasumi.Impact.Shape
#print axioms Kasumi.Impact.Shape.exponent_deriv
#print axioms Kasumi.Impact.Shape.right_slope_limit
#print axioms Kasumi.Impact.Shape.left_slope_limit
#print axioms Kasumi.Impact.Shape.tangent_bounds
#print axioms Kasumi.Impact.Shape.U_mono
#print axioms Kasumi.Impact.Shape.L_lt_U
#print axioms Kasumi.Impact.Shape.slope_lub
#print axioms Kasumi.Impact.Shape.forward_strict
#print axioms Kasumi.Impact.Shape.forward_optimal
#print axioms Kasumi.Impact.Shape.cap_slope
#print axioms Kasumi.Impact.Shape.weak_U
#print axioms Kasumi.Impact.Shape.cap_power_limit
#print axioms Kasumi.Impact.Shape.weak_cap
#print axioms Kasumi.Impact.Shape.fixed_ratio
#print axioms Kasumi.Impact.Shape.cap_ratio
#print axioms Kasumi.Impact.Shape.cap_ratio_gt
