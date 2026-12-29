import ImpactQuarterTest
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Differentiate the normalized speed at one quarter of the
transmitted rise. Keep the sound-speed prefactor separate. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set Real

def exponent (g : ℝ) := (g-1)/(2*g)
def contrast (h g : ℝ) := (1+g*h)/(1-g*h/2)
def prefactor (h g : ℝ) := 2*Real.sqrt (1+g*h)/(g-1)
def logPrefactorRate (h g : ℝ) := h/(2*(1+g*h)) - 1/(g-1)
def damping (h g : ℝ) := Real.exp (-(Real.log (contrast h g)*exponent g))
def decayRate (h g : ℝ) :=
  3*h/(2*(1+g*h)*(1-g*h/2)) * exponent g + Real.log (contrast h g)/(2*g^2)

structure Regime (h g : ℝ) : Prop where
  strength : 0 < h
  lower : 1 < g
  upper : g*h < 1

variable {h g : ℝ}

theorem bounds (p : Regime h g) :
    0 < g ∧ 0 < 1+g*h ∧ 0 < 1-g*h/2 ∧
    exponent g ∈ Ioo 0 (1/2) ∧ contrast h g ∈ Ioo 1 4 := by
  have hg := zero_lt_one.trans p.lower
  have hx := mul_pos hg p.strength
  have hd : 0 < 1-g*h/2 := by linarith [p.upper]
  unfold exponent contrast
  refine ⟨hg,by linarith,hd,⟨div_pos (sub_pos.mpr p.lower) (by positivity),?_⟩,?_,?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · rw [lt_div_iff₀ hd]
    linarith
  rw [div_lt_iff₀ hd]
  linarith [p.upper]

theorem exponent_deriv (hg : 0 < g) : HasDerivAt exponent (1/(2*g^2)) g := by
  have hg' := hasDerivAt_id' g
  apply ((hg'.sub_const 1).div (hg'.const_mul 2) (by positivity)).congr_deriv
  field_simp
  ring

theorem contrast_deriv (p : Regime h g) :
    HasDerivAt (fun x => Real.log (contrast h x)) (3*h/(2*(1+g*h)*(1-g*h/2))) g := by
  obtain ⟨_,ha,hb,_,hc⟩ := bounds p
  have hd := (hasDerivAt_id' g).mul_const h
  have hm := (hd.const_add 1).div ((hd.div_const 2).const_sub 1) hb.ne'
  have hb' : 0 < 2-g*h := by linarith
  apply (hm.log (zero_lt_one.trans hc.1).ne').congr_deriv
  field_simp
  ring

theorem prefactor_deriv (p : Regime h g) :
    HasDerivAt (prefactor h) (prefactor h g * logPrefactorRate h g) g := by
  have ha := (bounds p).2.1
  have hp := sub_pos.mpr p.lower
  have hq := Real.sqrt_pos.mpr ha
  have hd := hasDerivAt_id' g
  have hs := (((hd.mul_const h).const_add 1).sqrt ha.ne').const_mul 2
  apply (hs.div (hd.sub_const 1) hp.ne').congr_deriv
  unfold prefactor logPrefactorRate
  field_simp
  linear_combination -4*h*(g-1)^3 * Real.sq_sqrt ha.le

theorem damping_deriv (p : Regime h g) :
    HasDerivAt (damping h) (-(damping h g * decayRate h g)) g := by
  apply ((contrast_deriv p).mul (exponent_deriv (bounds p).1)).neg.exp.congr_deriv
  unfold damping decayRate
  ring

theorem damping_cancel (p : Regime h g) :
    damping h g * (contrast h g)^(exponent g) = 1 := by
  rw [damping,Real.rpow_def_of_pos (zero_lt_one.trans (bounds p).2.2.2.2.1),
    ←Real.exp_add,neg_add_cancel,Real.exp_zero]

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.bounds
#print axioms Kasumi.Impact.Echo.exponent_deriv
#print axioms Kasumi.Impact.Echo.contrast_deriv
#print axioms Kasumi.Impact.Echo.prefactor_deriv
#print axioms Kasumi.Impact.Echo.damping_deriv
#print axioms Kasumi.Impact.Echo.damping_cancel
