import ImpactResidual
import ImpactScatter

/-! A second interface with known upstream material and load preserves
the order of incoming pressure rises. The reflected waves need not lie
on the same branch, and the zero-amplitude reflection is included. -/
noncomputable section
namespace Kasumi.Impact.Echo

variable (a : Fluid) {x y q : ℝ}

theorem density_ratio_le (hx : 0 ≤ x) (h : x ≤ y) : a.r x ≤ a.r y := by
  rw [Fluid.r,Fluid.r,div_le_div_iff₀ (sub_pos.mpr (a.K_gt hx))
    (sub_pos.mpr (a.K_gt (hx.trans h)))]
  unfold Fluid.K
  linarith only [mul_nonneg a.A_pos.le (sub_nonneg.mpr h)]

theorem sound_level (hx : 0 ≤ x) :
    (a.post x hx).c^2 = a.g.γ/a.ρ * a.level x := by
  rw [Fluid.c_sq,Fluid.A,a.post_P,Fluid.level]
  change a.g.γ * (a.P+x) / (a.ρ*a.r x) = _
  rw [div_mul_eq_div_div]
  ring

theorem sound_le (hx : 0 ≤ x) (h : x ≤ y) :
    (a.post x hx).c ≤ (a.post y (hx.trans h)).c := by
  rw [←sq_le_sq₀ (Fluid.c_pos _).le (Fluid.c_pos _).le,sound_level,sound_level]
  exact mul_le_mul_of_nonneg_left (a.level_le hx h)
    (div_pos (zero_lt_one.trans a.g.exponent) a.density).le

theorem reflected_compression (hx : 0 ≤ x) (h : x ≤ y) (hq : y ≤ q) :
    (a.post y (hx.trans h)).curve (q-y) ≤ (a.post x hx).curve (q-x) := by
  have hxq := sub_nonneg.mpr (h.trans hq)
  have hyq := sub_nonneg.mpr hq
  have hk : (a.post x hx).K (q-x) ≤ (a.post y (hx.trans h)).K (q-y) := by
    rw [Fluid.K,Fluid.K,Fluid.A,Fluid.A,a.post_P,a.post_P,Fluid.B,Fluid.B]
    change a.g.γ * (a.P+x) + (a.g.γ+1)/2 * (q-x) ≤
      a.g.γ * (a.P+y) + (a.g.γ+1)/2 * (q-y)
    linarith only [mul_nonneg (sub_nonneg.mpr a.g.exponent.le) (sub_nonneg.mpr h)]
  have hz : (a.post x hx).Z (q-x) ≤ (a.post y (hx.trans h)).Z (q-y) :=
    Real.sqrt_le_sqrt (mul_le_mul (mul_le_mul_of_nonneg_left
      (density_ratio_le a hx h) a.density.le) hk (Fluid.K_pos _ hxq).le
      (a.rho_post (hx.trans h)).le)
  rw [Fluid.curve_compress _ hyq,Fluid.curve_compress _ hxq,Fluid.v,Fluid.v]
  exact (div_le_div_of_nonneg_left hyq (Fluid.Z_pos _ hxq) hz).trans
    (div_le_div_of_nonneg_right (sub_le_sub_left h q) (Fluid.Z_pos _ hxq).le)

theorem post_fraction (hx : 0 ≤ x) (q : ℝ) :
    1+(q-x)/(a.post x hx).P = (a.P+q)/(a.P+x) := by
  rw [a.post_P,←div_self (add_pos_of_pos_of_nonneg a.P_pos hx).ne',←add_div]
  congr 1
  ring

theorem reflected_expansion (hx : 0 ≤ x) (h : x ≤ y) (hq : 0 ≤ q) (hq' : q ≤ x) :
    (a.post y (hx.trans h)).curve (q-y) ≤ (a.post x hx).curve (q-x) := by
  have hp := add_pos_of_pos_of_nonneg a.P_pos hq
  have ht := add_pos_of_pos_of_nonneg a.P_pos hx
  have hr := Real.rpow_le_rpow (div_pos hp (add_pos_of_pos_of_nonneg a.P_pos (hx.trans h))).le
    (div_le_div_of_nonneg_left hp.le ht (add_le_add_left h _)) a.expansion_pos.le
  have hu := Real.rpow_le_one (div_pos hp ht).le
    ((div_le_one ht).mpr (add_le_add_left hq' _)) a.expansion_pos.le
  rw [Fluid.curve_expand _ (sub_nonpos.mpr (hq'.trans h)),
    Fluid.curve_expand _ (sub_nonpos.mpr hq'),Fluid.rarefy,Fluid.rarefy,
    post_fraction,post_fraction]
  have hc := sub_pos.mpr a.g.exponent
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hr 1)
    (div_pos (mul_pos zero_lt_two (a.post y (hx.trans h)).c_pos) hc).le).trans
    (mul_le_mul_of_nonpos_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sound_le a hx h) zero_le_two) hc.le) (sub_nonpos.mpr hu))

theorem reflected_le (hx : 0 ≤ x) (h : x ≤ y) (hq : 0 ≤ q) :
    (a.post y (hx.trans h)).curve (q-y) ≤ (a.post x hx).curve (q-x) := by
  rcases le_total y q with hy|hy
  · exact reflected_compression a hx h hy
  rcases le_total q x with hx'|hx'
  · exact reflected_expansion a hx h hq hx'
  have hd : -(a.post y (hx.trans h)).P < q-y := by
    rw [a.post_P]
    linarith only [a.P_pos,hq]
  have hu := (a.post y (hx.trans h)).curve_strict.monotoneOn hd
    (neg_neg_of_pos (a.post y (hx.trans h)).P_pos) (sub_nonpos.mpr hy)
  rw [Fluid.curve_zero] at hu
  rw [Fluid.curve_compress _ (sub_nonneg.mpr hx'),←Fluid.load_v]
  exact hu.trans (Load.nonneg _ (sub_nonneg.mpr hx'))

variable {i j : Incident}

/-- The signed residual margin controls the full incident velocity gap. -/
theorem transfer_residual (L : Load) (ha : i.a = j.a) (hx : i.d ≤ j.d) :
    j.residual L (i.star L) ≤ i.v - j.v := by
  have h : j.post.curve (i.star L-j.d) ≤ i.post.curve (i.star L-i.d) := by
    rw [Incident.post,Incident.post,←ha]
    exact reflected_le i.a i.strong.le hx (i.star_pos L).le
  rw [Incident.residual,i.speed]
  linarith only [h]

theorem transfer_strict (L : Load) (ha : i.a = j.a) (hx : i.d < j.d) :
    i.star L < j.star L := by
  have hv : i.v < j.v := by
    rw [Incident.v,Incident.v,←ha]
    exact i.a.v_strict i.strong.le hx
  rw [←not_le,j.compare_high L (i.star_pos L).le,not_le]
  exact (transfer_residual L ha hx.le).trans_lt (sub_neg.mpr hv)

theorem transfer_iff (L : Load) (ha : i.a = j.a) :
    i.star L = j.star L ↔ i.d = j.d := by
  constructor
  · intro h
    exact le_antisymm (le_of_not_gt (fun hx => (transfer_strict L ha.symm hx).ne h.symm))
      (le_of_not_gt (fun hx => (transfer_strict L ha hx).ne h))
  intro hd
  have he : i = j := by
    cases i
    cases j
    simp_all only [Incident.mk.injEq,and_self]
  rw [he]

/-- Every admissible load, including the solid, has this upper secant. -/
theorem load_increment (L : Load) (hx : 0 ≤ x) (h : x ≤ y) :
    L.v y - L.v x ≤ 1/L.Z 0 * (y-x) := by
  calc
    _ ≤ y/L.Z y - x/L.Z y :=
      sub_le_sub_left (div_le_div_of_nonneg_left hx (L.Z_pos hx) (L.Z_mono h)) _
    _ = (y-x)/L.Z y := (sub_div _ _ _).symm
    _ ≤ (y-x)/L.Z 0 := div_le_div_of_nonneg_left (sub_nonneg.mpr h)
      (L.Z_pos le_rfl) (L.Z_mono (hx.trans h))
    _ = _ := by ring

variable {d D : ℝ}

theorem shock_increment (hd : 0 ≤ d) (hx : d ≤ x) (h : x ≤ y) :
    (a.post d hd).curve (y-d) - (a.post d hd).curve (x-d) ≤
      (a.post d hd).c / a.A * (y-x) := by
  let b := a.post d hd
  have he : 1/b.load.Z 0 = b.c/b.A := by
    rw [b.load_Z,div_eq_div_iff (b.Z_pos le_rfl).ne' b.A_pos.ne',one_mul,mul_comm,
      ←b.at_zero.2.2.1,b.Zs le_rfl,Fluid.K,mul_zero,add_zero]
  have hm : a.A ≤ b.A := by
    unfold b
    rw [Fluid.A,Fluid.A,a.post_P]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hd) (zero_lt_one.trans a.g.exponent).le
  have hs := load_increment b.load (sub_nonneg.mpr hx) (sub_le_sub_right h d)
  rw [b.load_v,b.load_v,he,sub_sub_sub_cancel_right] at hs
  rw [Fluid.curve_compress _ (sub_nonneg.mpr (hx.trans h)),
    Fluid.curve_compress _ (sub_nonneg.mpr hx)]
  exact hs.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left b.c_pos.le a.A_pos hm) (sub_nonneg.mpr h))

/-- The Bernoulli bound at the smaller pressure avoids differentiating
across the change between the fan and the compressive wave. -/
theorem release_secant (hd : 0 ≤ d) (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ d) :
    (a.post d hd).curve (y-d) - (a.post d hd).curve (x-d) ≤
      (a.post d hd).c / (a.g.γ*(a.P+x)) * (y-x) := by
  have hp := add_pos_of_pos_of_nonneg a.P_pos hx
  have ht := add_pos_of_pos_of_nonneg a.P_pos hd
  have hg := zero_lt_one.trans a.g.exponent
  have hk := sub_pos.mpr a.g.exponent
  have hv : a.expansion ≤ 1 := by
    rw [Fluid.expansion,div_le_one (mul_pos zero_lt_two hg)]
    linarith only [hg]
  have hr := div_nonneg (sub_nonneg.mpr h) hp.le
  have hs := rpow_one_add_le_one_add_mul_self ((neg_nonpos.mpr zero_le_one).trans hr) a.expansion_pos.le hv
  have hu := Real.rpow_le_one (div_pos hp ht).le
    ((div_le_one ht).mpr (add_le_add_left (h.trans hy) _)) a.expansion_pos.le
  have hv' : ((a.P+y)/(a.P+d))^a.expansion - ((a.P+x)/(a.P+d))^a.expansion ≤
      a.expansion * ((y-x)/(a.P+x)) := by
    rw [show (a.P+y)/(a.P+d) = (a.P+x)/(a.P+d) * (1+(y-x)/(a.P+x)) by
          field_simp
          ring,
        Real.mul_rpow (div_pos hp ht).le (add_nonneg zero_le_one hr)]
    have hm := mul_le_mul_of_nonneg_left hs
      (Real.rpow_nonneg (div_pos hp ht).le a.expansion)
    have hn := mul_le_mul_of_nonneg_right hu (mul_nonneg a.expansion_pos.le hr)
    linarith only [hm,hn]
  rw [Fluid.curve_expand _ (sub_nonpos.mpr hy),
    Fluid.curve_expand _ (sub_nonpos.mpr (h.trans hy)),Fluid.rarefy,Fluid.rarefy,
    post_fraction,post_fraction,←mul_sub,sub_sub_sub_cancel_right]
  refine (mul_le_mul_of_nonneg_left hv'
    (div_pos (mul_pos zero_lt_two (a.post d hd).c_pos) hk).le).trans_eq ?_
  rw [Fluid.expansion]
  field_simp
  ring

theorem release_increment (hd : 0 ≤ d) (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ d) :
    (a.post d hd).curve (y-d) - (a.post d hd).curve (x-d) ≤
      (a.post d hd).c / a.A * (y-x) := by
  have hg := zero_lt_one.trans a.g.exponent
  exact (release_secant a hd hx h hy).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (a.post d hd).c_pos.le a.A_pos
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hx) hg.le)) (sub_nonneg.mpr h))

theorem curve_increment (hd : 0 ≤ d) (hx : 0 ≤ x) (h : x ≤ y) :
    (a.post d hd).curve (y-d) - (a.post d hd).curve (x-d) ≤
      (a.post d hd).c / a.A * (y-x) := by
  rcases le_total d x with hx'|hx'
  · exact shock_increment a hd hx' h
  rcases le_total y d with hy|hy
  · exact release_increment a hd hx h hy
  linarith only [release_increment a hd hx hx' le_rfl,shock_increment a hd le_rfl hy]

/-- An explicit uniform inverse Lipschitz constant for rises up to D. -/
def transferFactor (L : Load) (D : ℝ) (hD : 0 ≤ D) :=
  2*a.Z D*((a.post D hD).c/a.A + 1/L.Z 0)

theorem transferFactor_pos (L : Load) (hD : 0 ≤ D) : 0 < transferFactor a L D hD :=
  mul_pos (mul_pos zero_lt_two (a.Z_pos hD))
    (add_pos (div_pos (a.post D hD).c_pos a.A_pos) (one_div_pos.mpr (L.Z_pos le_rfl)))

theorem transfer_ordered (L : Load) (ha : i.a = j.a) (hx : i.d ≤ j.d) (hj : j.d ≤ D) :
    j.d-i.d ≤ transferFactor j.a L D (j.strong.le.trans hj) * (j.star L-i.star L) := by
  have hs : i.star L ≤ j.star L := by
    rcases hx.eq_or_lt with h|h
    · exact ((transfer_iff L ha).mpr h).le
    exact (transfer_strict L ha h).le
  have hv : j.v-i.v ≤ j.residual L (j.star L) - j.residual L (i.star L) := by
    rw [j.star_eq]
    linarith only [transfer_residual L ha hx]
  have hc := curve_increment j.a j.strong.le (i.star_pos L).le hs
  have hl := load_increment L (i.star_pos L).le hs
  have hb := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (sound_le j.a j.strong.le hj) j.a.A_pos.le) (sub_nonneg.mpr hs)
  have hu : j.v-i.v ≤ ((j.a.post D (j.strong.le.trans hj)).c/j.a.A + 1/L.Z 0) *
      (j.star L-i.star L) := by
    unfold Incident.residual Incident.post at hv
    linarith only [hv,hc,hl,hb]
  have ht := j.a.load.secant i.strong.le hx
  rw [j.a.load_v,j.a.load_v] at ht
  have hm := j.a.load.strict.monotoneOn i.strong.le j.strong.le hx
  rw [j.a.load_v,j.a.load_v] at hm
  rw [transferFactor,mul_assoc,←j.a.load_Z D]
  unfold Incident.v at hu
  rw [ha] at hu
  exact ht.trans (mul_le_mul (mul_le_mul_of_nonneg_left (j.a.load.Z_mono hj) zero_le_two)
    hu (sub_nonneg.mpr hm) (mul_pos zero_lt_two (j.a.load.Z_pos (j.strong.le.trans hj))).le)

theorem transfer_inverse (L : Load) (ha : i.a = j.a) (hi : i.d ≤ D) (hj : j.d ≤ D) :
    |i.d-j.d| ≤ transferFactor i.a L D (i.strong.le.trans hi) * |i.star L-j.star L| := by
  have hp := (transferFactor_pos i.a L (i.strong.le.trans hi)).le
  rcases le_total j.d i.d with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (transfer_ordered L ha.symm h hi).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hp)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm (i.star L)]
  have hs := transfer_ordered L ha h hj
  rw [←ha] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hp)

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.density_ratio_le
#print axioms Kasumi.Impact.Echo.sound_level
#print axioms Kasumi.Impact.Echo.sound_le
#print axioms Kasumi.Impact.Echo.reflected_compression
#print axioms Kasumi.Impact.Echo.post_fraction
#print axioms Kasumi.Impact.Echo.reflected_expansion
#print axioms Kasumi.Impact.Echo.reflected_le
#print axioms Kasumi.Impact.Echo.transfer_residual
#print axioms Kasumi.Impact.Echo.transfer_strict
#print axioms Kasumi.Impact.Echo.transfer_iff
#print axioms Kasumi.Impact.Echo.load_increment
#print axioms Kasumi.Impact.Echo.shock_increment
#print axioms Kasumi.Impact.Echo.release_secant
#print axioms Kasumi.Impact.Echo.release_increment
#print axioms Kasumi.Impact.Echo.curve_increment
#print axioms Kasumi.Impact.Echo.transferFactor_pos
#print axioms Kasumi.Impact.Echo.transfer_ordered
#print axioms Kasumi.Impact.Echo.transfer_inverse
