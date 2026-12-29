import ImpactGaugeSign

/-! The cut at a nontrivial compression threshold is a single quadratic
radical. Its location is exact even if the level coincides with the end of
the calibration interval. No root of the forward Riemann problem is needed. -/
noncomputable section
namespace Kasumi.Impact.Gauge
open Set Echo

variable {o : Shot} {a : Fluid} {L : Load} {x g h z w : ℝ}

theorem margin_strict (L : Load) (hx : o.d < x) :
    StrictMonoOn (margin o L x) (Ici 1) := by
  intro g hg h _ hgh
  have hi : impedanceSq o x g < impedanceSq o x h :=
    mul_lt_mul_of_pos_left (add_lt_add_left
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (add_lt_add_right hgh 1)
        (o.rise.trans hx)) zero_lt_two) _) (stiff_density_pos o)
  have hp := impedance_positive hx.le hg
  rw [margin,margin,trial,if_pos hx.le,compress,compress]
  exact sub_lt_sub_right (sub_lt_sub_left (div_lt_div_of_pos_left (sub_pos.mpr hx)
    (Real.sqrt_pos.mpr hp) (Real.sqrt_lt_sqrt hp.le hi)) _) _

theorem margin_mono (L : Load) (hx : o.d ≤ x) : MonotoneOn (margin o L x) (Ici 1) := by
  rcases hx.eq_or_lt with rfl|h
  · intro g _ k _ _
    simp [margin,trial,compress]
  exact (margin_strict L h).monotoneOn

theorem speeds_order (L : Load) (hx : o.d < x) (hg : 1 ≤ g)
    (hp : 0 ≤ key o L x g) : L.v x < o.piston := by
  have hm := (compression_sign L hx.le hg).2.mpr hp
  rw [margin,trial,if_pos hx.le,compress] at hm
  exact lt_of_le_of_lt (sub_nonneg.mp hm) (sub_lt_self _
    (div_pos (sub_pos.mpr hx) (Real.sqrt_pos.mpr (impedance_positive hx.le hg))))

theorem speed_squares_lt (L : Load) (hx : o.d < x) (hg : 1 ≤ g)
    (hp : 0 ≤ key o L x g) : loadSq L x < pistonSq o := by
  have hy := o.rise.trans hx
  rw [piston_square,load_square L hy.le,sq_lt_sq₀ (L.positive hy).le (piston_pos o).le]
  exact speeds_order L hx hg hp

def gain (o : Shot) (L : Load) (x : ℝ) :=
  2*(x-o.d)^2 / (x*stiffDensity o*(pistonSq o-loadSq L x)^2)

def compressCut (o : Shot) (L : Load) (x : ℝ) (hx : o.d < x) : Cut where
  a := gain o L x * (pistonSq o+loadSq L x) - 2*(o.K-o.d)/x - 1
  b := 4*gain o L x^2 * pistonSq o * loadSq L x
  radicand := by
    rw [piston_square,load_square L (o.rise.trans hx).le]
    positivity

theorem gain_positive (hx : o.d < x) (hp : L.v x < o.piston) : 0 < gain o L x := by
  have hy := o.rise.trans hx
  have he := (sq_lt_sq₀ (L.positive hy).le (piston_pos o).le).mpr hp
  rw [gain,piston_square,load_square L hy.le]
  exact div_pos (mul_pos zero_lt_two (sq_pos_of_pos (sub_pos.mpr hx)))
    (mul_pos (mul_pos hy (stiff_density_pos o)) (sq_pos_of_pos (sub_pos.mpr he)))

theorem cut_expansion (hx : o.d < x) (hp : L.v x < o.piston) :
    value (compressCut o L x hx) =
      gain o L x * (o.piston+L.v x)^2 - 2*(o.K-o.d)/x - 1 := by
  have hy := o.rise.trans hx
  have hk := mul_pos (mul_pos (mul_pos zero_lt_two (gain_positive hx hp)) (piston_pos o))
    (L.positive hy)
  simp only [value,compressCut,piston_square,load_square L hy.le]
  rw [show 4*gain o L x^2*o.piston^2*(L.v x)^2 = (2*gain o L x*o.piston*L.v x)^2 by ring,
    Real.sqrt_sq hk.le]
  ring

theorem gain_cancel (hx : o.d < x) (hp : L.v x < o.piston) :
    gain o L x * (o.piston+L.v x)^2 =
      2*((x-o.d)/(o.piston-L.v x))^2/(stiffDensity o*x) := by
  have hy := o.rise.trans hx
  have hs := add_pos (piston_pos o) (L.positive hy)
  have hm := sub_pos.mpr hp
  have hr := stiff_density_pos o
  rw [gain,piston_square,load_square L hy.le,sq_sub_sq,mul_pow]
  field_simp
  ring

theorem cut_formula (hx : o.d < x) (hp : L.v x < o.piston) :
    value (compressCut o L x hx) = stiffExponent o x ((x-o.d)/(o.piston-L.v x)) := by
  rw [cut_expansion hx hp,gain_cancel hx hp,stiffExponent,←stiff_mass]
  have hy := o.rise.trans hx
  have hr := stiff_density_pos o
  have hm := sub_pos.mpr hp
  field_simp
  ring

theorem exponent_order (o : Shot) (hx : 0 < x) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    stiffExponent o x z ≤ stiffExponent o x w ↔ z ≤ w := by
  rw [stiffExponent,stiffExponent,sub_le_sub_iff_right,
    div_le_div_iff_of_pos_right (mul_pos (stiff_density_pos o) hx),
    mul_le_mul_iff_of_pos_left zero_lt_two,sub_le_sub_iff_right,sq_le_sq₀ hz hw]

theorem exponent_trial (hx : o.d ≤ x) (hg : 1 ≤ g) :
    stiffExponent o x (Real.sqrt (impedanceSq o x g)) = g := by
  rw [stiffExponent,Real.sq_sqrt (impedance_positive hx hg).le,←stiff_mass,impedanceSq]
  have hy := o.rise.trans_le hx
  have hr := stiff_density_pos o
  field_simp
  ring

/-- The two open sides and the equality case share the same ordered key. -/
theorem cut_margin (hx : o.d < x) (hp : L.v x < o.piston) (hg : 1 ≤ g) :
    SameSign (margin o L x g) (g - value (compressCut o L x hx)) := by
  let u := (x-o.d)/(o.piston-L.v x)
  let v := Real.sqrt (impedanceSq o x g)
  have hu : 0 < u := div_pos (sub_pos.mpr hx) (sub_pos.mpr hp)
  have hv : 0 < v := Real.sqrt_pos.mpr (impedance_positive hx.le hg)
  have he : stiffExponent o x v = g := exponent_trial hx.le hg
  have hc : value (compressCut o L x hx) = stiffExponent o x u := cut_formula hx hp
  have hy := o.rise.trans hx
  rw [margin,trial,if_pos hx.le,compress,hc]
  change SameSign (o.piston-(x-o.d)/v-L.v x) (g - stiffExponent o x u)
  constructor
  · rw [sub_nonpos,sub_nonpos,←he,exponent_order o hy hv.le hu.le]
    unfold u
    rw [le_div_iff₀ (sub_pos.mpr hp),sub_le_comm,le_div_iff₀ hv,mul_comm v]
  · rw [sub_nonneg,sub_nonneg,←he,exponent_order o hy hu.le hv.le]
    unfold u
    rw [div_le_iff₀ (sub_pos.mpr hp),le_sub_comm,div_le_iff₀ hv,mul_comm v]

theorem compress_cut (ha : Fits o a) (hx : o.d < x) (hp : L.v x < o.piston) :
    let c := value (compressCut o L x hx)
    (x ≤ (incident o a).star L ↔ c ≤ a.g.γ) ∧
    ((incident o a).star L ≤ x ↔ a.g.γ ≤ c) ∧
    ((incident o a).star L = x ↔ a.g.γ = c) := by
  intro c
  have h := cut_margin hx hp a.g.exponent.le
  have hy := o.rise.trans hx
  exact ⟨(pressure_ge_iff ha L hy).trans (h.2.trans sub_nonneg),
    (pressure_le_iff ha L hy).trans (h.1.trans sub_nonpos),
    (pressure_eq_iff ha L hy).trans ((sign_zero h).trans sub_eq_zero)⟩

end Kasumi.Impact.Gauge
#print axioms Kasumi.Impact.Gauge.margin_strict
#print axioms Kasumi.Impact.Gauge.margin_mono
#print axioms Kasumi.Impact.Gauge.speeds_order
#print axioms Kasumi.Impact.Gauge.speed_squares_lt
#print axioms Kasumi.Impact.Gauge.gain_positive
#print axioms Kasumi.Impact.Gauge.cut_expansion
#print axioms Kasumi.Impact.Gauge.gain_cancel
#print axioms Kasumi.Impact.Gauge.cut_formula
#print axioms Kasumi.Impact.Gauge.exponent_order
#print axioms Kasumi.Impact.Gauge.exponent_trial
#print axioms Kasumi.Impact.Gauge.cut_margin
#print axioms Kasumi.Impact.Gauge.compress_cut
