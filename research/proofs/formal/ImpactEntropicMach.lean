import ImpactEntropicSwitch

/-! An exponent gap forces a quantitative heat ratio on every shot.
At an entropy collision it also forces a split of shock-relative
normal Mach numbers. The common laboratory front speed need not
imply a common Mach number, since sound speeds vary across fits. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Echo

variable {o : Shot} {a b : Fluid} {g h r : ℝ}

theorem normalized_ratio (hg : 1 < g) (hh : g < h) (hr : 1 < r) :
    (h+1)*Shape.F g r < (g+1)*Shape.F h r := by
  let f := fun t => (g+1)*Shape.F h t - (h+1)*Shape.F g t
  let d := fun t => (g+1)*Shape.Fr h t - (h+1)*Shape.Fr g t
  let k := fun t => (g+1)*Shape.Frr h t - (h+1)*Shape.Frr g t
  have hf (t : ℝ) (ht : 0 < t) : HasDerivAt f (d t) t :=
    ((Shape.first h ht).const_mul (g+1)).sub ((Shape.first g ht).const_mul (h+1))
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt d (k t) t :=
    ((Shape.second (hg.trans hh) ht).const_mul (g+1)).sub
      ((Shape.second hg ht).const_mul (h+1))
  apply sub_pos.mp
  refine Shape.rise (f := f) (by simp [f,Shape.one]) hf (fun _ ht =>
    Shape.rise (f := d) (by simp [d,Shape.slope_one]) hd ?_ ht) hr
  intro t ht
  have hp := zero_lt_one.trans hg
  have hq := hp.trans hh
  have hv := sub_pos.mpr ht
  have hk : t^(g-2) < t^(h-2) := Real.rpow_lt_rpow_of_exponent_lt ht (sub_lt_sub_right hh 2)
  unfold k Shape.Frr
  linarith only [mul_pos (by positivity : 0 < (g+1)*(h+1)*(t-1)) (sub_pos.mpr hk)]

theorem heat_ratio (ha : Fits o a) (hb : Fits o b) (hg : a.g.γ < b.g.γ) :
    (b.g.γ+1)*a.heat o.d < (a.g.γ+1)*b.heat o.d := by
  rw [ha.heat,hb.heat,Shot.loss,Shot.loss]
  linarith only [mul_lt_mul_of_pos_left (normalized_ratio a.g.exponent hg o.r_gt) o.factor_pos]

def normal (o : Shot) (a : Fluid) := a.s o.d / a.c

theorem normal_gt (o : Shot) (a : Fluid) : 1 < normal o a :=
  (one_lt_div a.c_pos).mpr (a.shock o.rise)

theorem normal_formula (ha : Fits o a) :
    (normal o a)^2 = 1 + (a.g.γ+1)*halfWidth o/(1-a.g.γ*halfWidth o) := by
  have he : a.A = modulus o*(1-a.g.γ*halfWidth o) := effective ha
  rw [normal,a.relative o.rise.le,Fluid.B,he]
  congr 1
  rw [div_eq_div_iff (by rw [←he]; exact a.A_pos.ne') (sub_pos.mpr (admissible ha)).ne']
  linear_combination -(a.g.γ+1)*(1-a.g.γ*halfWidth o)*width_eq o

theorem normal_strict (ha : Fits o a) (hb : Fits o b) (hg : a.g.γ < b.g.γ) :
    normal o a < normal o b := by
  have hp := positive o
  have hg' := zero_lt_one.trans a.g.exponent
  have hh := hg'.trans hg
  have hi := mul_lt_mul_of_pos_right hg hp
  apply lt_of_pow_lt_pow_left₀ 2 (zero_lt_one.trans (normal_gt o b)).le
  rw [normal_formula ha,normal_formula hb]
  exact add_lt_add_left (div_lt_div₀ (mul_lt_mul_of_pos_right (add_lt_add_right hg 1) hp)
    (sub_le_sub_left hi.le 1) (by positivity) (sub_pos.mpr (admissible hb))) _

theorem split_mach (ha : Fits o a) (hb : Fits o b) (hg : a.g.γ < b.g.γ)
    (hs : b.production o.d ≤ a.production o.d) :
    (normal o a)^2 < 1+(a.g.γ+1)/(b.g.γ-a.g.γ) ∧
    1+(b.g.γ+1)/(a.g.γ+1) < (normal o b)^2 := by
  have hp := positive o
  have hv := zero_lt_one.trans a.g.exponent
  have hw := hv.trans hg
  have hl : 1 < (1+a.g.γ+b.g.γ)*halfWidth o := by
    apply lt_of_not_ge
    intro h
    rw [production_formula ha,production_formula hb] at hs
    exact (not_le.mpr (mul_lt_mul_of_pos_left (weak_order (shapes hb hg) h)
      (unit_positive o))) hs
  rw [normal_formula ha,normal_formula hb,add_lt_add_iff_left,add_lt_add_iff_left,
    div_lt_div_iff₀ (sub_pos.mpr (admissible ha)) (sub_pos.mpr hg),
    div_lt_div_iff₀ (by positivity) (sub_pos.mpr (admissible hb))]
  constructor
  · linarith only [mul_lt_mul_of_pos_left (admissible hb) (by positivity : 0 < a.g.γ+1)]
  linarith only [mul_lt_mul_of_pos_left hl (by positivity : 0 < b.g.γ+1)]

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.normalized_ratio
#print axioms Kasumi.Impact.Entropic.heat_ratio
#print axioms Kasumi.Impact.Entropic.normal_gt
#print axioms Kasumi.Impact.Entropic.normal_formula
#print axioms Kasumi.Impact.Entropic.normal_strict
#print axioms Kasumi.Impact.Entropic.split_mach
