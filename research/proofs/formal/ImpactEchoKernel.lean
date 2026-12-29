import ImpactCaloric

/-! Inverse reflection. Normalize pressure by K−d/2 and write
h = d/(2K−d), z = h−x/(K−d/2) for the transmitted rise x.
The rarefaction extends from −h to h in these variables. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Real Set

def logSlope (g h z : ℝ) :=
  Real.log (1+g*h)/(2*g) - (g+1)/(2*g)*Real.log (1-g*z)

def density (g h z : ℝ) := Real.exp (logSlope g h z)

def speed (g h z : ℝ) :=
  2/(g-1)*(Real.sqrt (1+g*h) - (1-g*z)*density g h z)

def ratio (a b h z : ℝ) := logSlope b h z - logSlope a h z

def gap (a b h z : ℝ) := speed b h z - speed a h z

structure Range (a b h : ℝ) : Prop where
  first : 1 < a
  order : a < b
  width : 0 < h
  sound : b*h < 1

variable {a b h g z : ℝ}

theorem inc {l r : ℝ} {f f' : ℝ → ℝ} (hl : l < r)
    (hd : ∀ x ∈ Icc l r, HasDerivAt f (f' x) x)
    (hp : ∀ x ∈ Ioo l r, 0 < f' x) : f l < f r := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f f' hl
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have hy := hp t ht
  rw [he,lt_div_iff₀ (sub_pos.mpr hl),zero_mul] at hy
  exact sub_pos.mp hy

theorem weakInc {l r : ℝ} {f f' : ℝ → ℝ} (hl : l ≤ r)
    (hd : ∀ x ∈ Icc l r, HasDerivAt f (f' x) x)
    (hp : ∀ x ∈ Ioo l r, 0 ≤ f' x) : f l ≤ f r := by
  rcases hl.eq_or_lt with rfl|hr
  · exact le_rfl
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f f' hr
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have hy := hp t ht
  rw [he,le_div_iff₀ (sub_pos.mpr hr),zero_mul] at hy
  exact sub_nonneg.mp hy

theorem domain (p : Range a b h) (hz : z ∈ Icc (-h) h) :
    0 < 1-a*z ∧ 0 < 1-b*z ∧ 0 < 1+z := by
  have ha := zero_lt_one.trans p.first
  have hb := ha.trans p.order
  have ht := p.first.trans p.order
  have hh := (lt_mul_of_one_lt_left p.width ht).trans p.sound
  exact ⟨sub_pos.mpr ((mul_le_mul_of_nonneg_left hz.2 ha.le).trans_lt
    ((mul_lt_mul_of_pos_right p.order p.width).trans p.sound)),
    sub_pos.mpr ((mul_le_mul_of_nonneg_left hz.2 hb.le).trans_lt p.sound),by linarith [hz.1]⟩

theorem log_deriv (h : ℝ) (hg : 1 < g) (hz : 0 < 1-g*z) :
    HasDerivAt (logSlope g h) ((g+1)/(2*(1-g*z))) z := by
  have hp := zero_lt_one.trans hg
  have hd := ((hasDerivAt_id' z).const_mul g).const_sub 1
  apply (((hd.log hz.ne').const_mul ((g+1)/(2*g))).const_sub (Real.log (1+g*h)/(2*g))).congr_deriv
  field_simp
  ring

theorem speed_deriv (h : ℝ) (hg : 1 < g) (hz : 0 < 1-g*z) :
    HasDerivAt (speed g h) (density g h z) z := by
  have hp := sub_pos.mpr hg
  have hd : HasDerivAt (density g h) (density g h z * ((g+1)/(2*(1-g*z)))) z :=
    (log_deriv h hg hz).exp
  have he := (((hasDerivAt_id' z).const_mul g).const_sub 1).mul hd
  apply ((he.const_sub (Real.sqrt (1+g*h))).const_mul (2/(g-1))).congr_deriv
  field_simp
  ring

theorem speed_formula (hg : 1 < g) (hh : 0 < h) (hz : 0 < 1-g*z) :
    speed g h z = 2 * Real.sqrt (1+g*h)/(g-1) *
      (1 - ((1-g*z)/(1+g*h))^((g-1)/(2*g))) := by
  have gp := zero_lt_one.trans hg
  have hp : 0 < 1+g*h := by positivity
  have eqn : (1-g*z)*density g h z =
      Real.sqrt (1+g*h)*((1-g*z)/(1+g*h))^((g-1)/(2*g)) := by
    rw [density,logSlope,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hp,
      Real.rpow_def_of_pos (div_pos hz hp),Real.log_div hz.ne' hp.ne',←Real.exp_add]
    conv_lhs => lhs; rw [←Real.exp_log hz]
    rw [←Real.exp_add]
    congr 1
    field_simp
    ring
  rw [speed,eqn]
  ring

theorem origin (hg : 1 < g) (hh : 0 < h) : speed g h (-h) = 0 := by
  have gp := zero_lt_one.trans hg
  have hp : 0 < 1+g*h := by positivity
  have he : 1-g*(-h) = 1+g*h := by ring
  rw [speed_formula hg hh (by rw [he]; exact hp),he,div_self hp.ne',Real.one_rpow,sub_self,mul_zero]

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.inc
#print axioms Kasumi.Impact.Echo.weakInc
#print axioms Kasumi.Impact.Echo.domain
#print axioms Kasumi.Impact.Echo.log_deriv
#print axioms Kasumi.Impact.Echo.speed_deriv
#print axioms Kasumi.Impact.Echo.speed_formula
#print axioms Kasumi.Impact.Echo.origin
