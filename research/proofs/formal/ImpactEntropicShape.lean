import ImpactEchoScale
import ImpactEntropyLaw

/-! At fixed upstream density, temperature and mechanical shot, the
heat capacity varies with the unknown exponent. Separate the scaled
entropy flux F from the logarithmic jump and its pressure derivative.
The closed-end extension at gx = 1 is used only for a limit. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Real Set Echo

def L (x : ℝ) := log (1+x) - log (1-x)
def J (g x : ℝ) := (L (g*x)/g - L x)/(g-1)
def F (g x : ℝ) := (1-g*x)*J g x
def kernel (g x : ℝ) := 2*(g+1)*x^2/((1-x)*(1+x)*(1-g*x)*(1+g*x))
def unitFlux (o : Shot) := o.Z * modulus o / (o.ρ * o.θ)

variable {g x t : ℝ} {o : Shot} {a : Fluid}

theorem unit_positive (o : Shot) : 0 < unitFlux o :=
  div_pos (mul_pos o.Z_pos (modulus_pos o)) (mul_pos o.density o.warm)

theorem width_lt {g x : ℝ} (hg : 1 < g) (hx : 0 ≤ x) (hs : g*x < 1) : x < 1 :=
  (le_mul_of_one_le_left hx hg.le).trans_lt hs

theorem effective (h : Fits o a) :
    a.g.γ*a.P = modulus o*(1-a.g.γ*halfWidth o) := by
  rw [mul_sub,mul_one,mul_left_comm _ a.g.γ,width_eq,modulus,←h.secant,
    Fluid.K,Fluid.A,Fluid.B]
  ring

theorem ratios (h : Fits o a) :
    a.τ o.d = (1+a.g.γ*halfWidth o)/(1-a.g.γ*halfWidth o) ∧
    o.r = (1+halfWidth o)/(1-halfWidth o) := by
  have he := effective h
  have he' : a.g.γ*(a.P+o.d) = modulus o*(1+a.g.γ*halfWidth o) := by
    rw [mul_add,he,mul_add,mul_sub,mul_left_comm _ a.g.γ,width_eq]
    ring
  constructor
  · rw [Fluid.τ,←mul_div_mul_left _ _ (zero_lt_one.trans a.g.exponent).ne',
      he',he,mul_div_mul_left _ _ (modulus_pos o).ne']
  have h₁ : modulus o * (1+halfWidth o) = o.K := by
    rw [mul_add,mul_one,width_eq,modulus,sub_add_cancel]
  have h₂ : modulus o * (1-halfWidth o) = o.K-o.d := by
    rw [mul_sub,mul_one,width_eq,modulus]
    ring
  rw [Shot.r,←mul_div_mul_left (1+halfWidth o) _ (modulus_pos o).ne',h₁,h₂]

theorem sigma (h : Fits o a) : a.σ o.d = L (a.g.γ*halfWidth o) - a.g.γ*L (halfWidth o) := by
  have hw := positive o
  have hg := zero_lt_one.trans a.g.exponent
  rw [Fluid.σ,Jump.entropy,a.ratio o.rise.le,h.r,(ratios h).1,(ratios h).2,L,L,
    Real.log_div (by positivity) (sub_pos.mpr (admissible h)).ne',
    Real.log_div (by positivity) (sub_pos.mpr (width_lt a.g.exponent hw.le (admissible h))).ne']

theorem production_formula (h : Fits o a) :
    a.production o.d = unitFlux o * F a.g.γ (halfWidth o) := by
  have hc : a.g.cv = a.P / ((a.g.γ-1)*o.ρ) / o.θ := by
    have e := h.warm
    rw [temperature,h.density,div_eq_iff a.g.capacity.ne',mul_comm o.θ] at e
    exact (eq_div_iff o.warm.ne').mpr e.symm
  have hg := zero_lt_one.trans a.g.exponent
  have he := sub_pos.mpr a.g.exponent
  have hr := o.density
  have ht := o.warm
  have hm : a.P = modulus o*(1-a.g.γ*halfWidth o)/a.g.γ :=
    (eq_div_iff hg.ne').mpr ((mul_comm _ _).trans (effective h))
  rw [Fluid.production,h.Z,hc,sigma h,unitFlux,F,J,hm]
  field_simp
  ring

theorem J_zero (g : ℝ) : J g 0 = 0 := by simp [J,L]

theorem L_deriv (hx : 0 ≤ x) (h : x < 1) :
    HasDerivAt L (2/((1-x)*(1+x))) x := by
  have ha := sub_pos.mpr h
  have hb : 0 < 1+x := by positivity
  apply ((((hasDerivAt_id' x).const_add 1).log hb.ne').sub
    (((hasDerivAt_id' x).const_sub 1).log ha.ne')).congr_deriv
  field_simp
  ring

theorem J_deriv (hg : 1 < g) (hx : 0 ≤ x) (hs : g*x < 1) :
    HasDerivAt (J g) (kernel g x) x := by
  have hp := zero_lt_one.trans hg
  have ht := sub_pos.mpr hg
  have ha := sub_pos.mpr hs
  have hb : 0 < 1+g*x := by positivity
  have hc := sub_pos.mpr (width_lt hg hx hs)
  have hd : 0 < 1+x := by positivity
  have h := (L_deriv (mul_nonneg hp.le hx) hs).comp x ((hasDerivAt_id' x).const_mul g)
  apply (((h.div_const g).sub (L_deriv hx (width_lt hg hx hs))).div_const (g-1)).congr_deriv
  unfold kernel
  field_simp
  ring

theorem kernel_positive (hg : 1 < g) (hx : 0 < x) (hs : g*x < 1) : 0 < kernel g x := by
  have hp := zero_lt_one.trans hg
  have ht := sub_pos.mpr hs
  have hc := sub_pos.mpr (width_lt hg hx.le hs)
  unfold kernel
  positivity

theorem J_positive (hg : 1 < g) (hx : 0 < x) (hs : g*x < 1) : 0 < J g x := by
  have hu (t : ℝ) (ht : t ≤ x) := (mul_le_mul_of_nonneg_left ht
    (zero_lt_one.trans hg).le).trans_lt hs
  rw [←J_zero g]
  exact inc hx (fun t ht => J_deriv hg ht.1 (hu t ht.2))
    (fun t ht => kernel_positive hg ht.1 (hu t ht.2.le))

theorem F_positive (hg : 1 < g) (hx : 0 < x) (hs : g*x < 1) : 0 < F g x :=
  mul_pos (sub_pos.mpr hs) (J_positive hg hx hs)

theorem F_cap (hg : 1 < g) : F g (1/g) = 0 := by
  rw [F,mul_one_div_cancel (zero_lt_one.trans hg).ne',sub_self,zero_mul]

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.unit_positive
#print axioms Kasumi.Impact.Entropic.width_lt
#print axioms Kasumi.Impact.Entropic.effective
#print axioms Kasumi.Impact.Entropic.ratios
#print axioms Kasumi.Impact.Entropic.sigma
#print axioms Kasumi.Impact.Entropic.production_formula
#print axioms Kasumi.Impact.Entropic.J_zero
#print axioms Kasumi.Impact.Entropic.L_deriv
#print axioms Kasumi.Impact.Entropic.J_deriv
#print axioms Kasumi.Impact.Entropic.kernel_positive
#print axioms Kasumi.Impact.Entropic.J_positive
#print axioms Kasumi.Impact.Entropic.F_positive
#print axioms Kasumi.Impact.Entropic.F_cap
