import ImpactHeat
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Caloric identification at one compression. Fix the secant modulus K
and pressure increment d, with A = K - d/2 and B = d/2. In logarithmic
density x, compare the isentropic work primitives by their derivatives. -/
noncomputable section
namespace Kasumi.Impact
open Real Set

namespace Caloric

variable {A B x g : ℝ}

/-- A strict rise needs the sign only in the open interval. -/
theorem rise {a b : ℝ} {f f' : ℝ → ℝ} (hab : a < b)
    (hd : ∀ t, HasDerivAt f (f' t) t)
    (hp : ∀ t ∈ Ioo a b, 0 < f' t) : f a < f b := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have h := hp t ht
  rw [he, lt_div_iff₀ (sub_pos.mpr hab), zero_mul] at h
  exact sub_pos.mp h

theorem exp_skew (hx : 0 < x) : 2*x < exp x - exp (-x) := by
  have hd (t : ℝ) : HasDerivAt (fun z => exp z - exp (-z) - 2*z)
      (exp t + exp (-t) - 2) t := by
    convert ((Real.hasDerivAt_exp t).sub (hasDerivAt_id' t).neg.exp).sub
      ((hasDerivAt_id' t).const_mul 2) using 1
    ring
  have h := rise hx hd (fun t ht => by
    linarith only [Real.add_one_lt_exp ht.1.ne',Real.add_one_le_exp (-t)])
  simpa only [neg_zero,exp_zero,sub_self,mul_zero,sub_pos] using h

theorem exp_secant (hg : 1 ≤ g) : 1 - exp (-(x*g)) ≤ g * (1 - exp (-x)) := by
  have h := Real.add_one_le_exp (x + -(x*g))
  rw [Real.exp_add] at h
  have h' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (sub_nonneg.mpr hg)
  have hm : exp x * exp (-x) = 1 := by rw [←exp_add,add_neg_cancel,exp_zero]
  apply le_of_mul_le_mul_left _ (exp_pos x)
  linear_combination h + h' + g * hm

/-- Positive margin for the pressure derivative. The case g = 1 follows
from the strict exponential skew. The margin then increases in g. -/
theorem margin (hA : 0 < A) (hB : 0 < B) (hx : 0 < x)
    (hc : A * (exp x - 1) ≤ B * (exp x + 1)) (hg : 1 < g) :
    (A-B*g)*(x*g) < A*(1 - exp (-(x*g))) := by
  have hm : exp x * exp (-x) = 1 := by rw [←exp_add,add_neg_cancel,exp_zero]
  let F := fun t => A*(1 - exp (-(x*t))) - (A-B*t)*(x*t)
  have h₁ : 0 < F 1 := by
    simp only [F,mul_one]
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ exp x + 1 by positivity)
    linear_combination (mul_lt_mul_of_pos_left (exp_skew hx) hA) +
      (mul_le_mul_of_nonneg_right hc hx.le) + A * hm
  have h₂ : A * (1 - exp (-x)) < 2*B := by
    have h := mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)) hB
    linear_combination (mul_le_mul_of_nonneg_right hc (exp_pos (-x)).le) + h - (A-B)*hm
  have hd (t : ℝ) : HasDerivAt F (x * (2*B*t - A*(1-exp (-(x*t))))) t := by
    have ht := (hasDerivAt_id' t).const_mul x
    convert ((ht.neg.exp.const_sub 1).const_mul A).sub
      ((((hasDerivAt_id' t).const_mul B).const_sub A).mul ht) using 1
    ring
  apply sub_pos.mp (show 0 < F g from h₁.trans (rise hg hd ?_))
  intro t ht
  refine mul_pos hx (sub_pos.mpr ?_)
  linear_combination (mul_le_mul_of_nonneg_left (exp_secant (x := x) ht.1.le) hA.le) +
    (mul_lt_mul_of_pos_right h₂ (zero_lt_one.trans ht.1))

def excess (A B x g : ℝ) := (A/g-B)*(exp (x*g)-1)

theorem excess_drop (hA : 0 < A) (hB : 0 < B) (hx : 0 < x)
    (hc : A*(exp x - 1) ≤ B*(exp x + 1)) :
    StrictAntiOn (excess A B x) (Ioi 1) := by
  have hd (t : ℝ) (ht : 1 < t) : HasDerivAt (excess A B x)
      (exp (x*t) / t^2 * ((A-B*t)*(x*t) - A*(1 - exp (-(x*t))))) t := by
    have hp := zero_lt_one.trans ht
    convert (((hasDerivAt_const t A).div (hasDerivAt_id' t) hp.ne').sub_const B).mul
      (((hasDerivAt_id' t).const_mul x).exp.sub_const 1) using 1
    rw [exp_neg]
    have he := exp_pos (x*t)
    field_simp
    ring
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
  intro t ht
  have h : 1 < t := interior_subset ht
  rw [(hd t h).deriv]
  exact mul_neg_of_pos_of_neg (div_pos (exp_pos _) (sq_pos_of_pos (zero_lt_one.trans h)))
    (sub_neg.mpr (margin hA hB hx hc h))

/-- Primitive in log density, vanishing at the uncompressed state. -/
def primitive (A B g x : ℝ) :=
  (A/g-B) * ((exp (x*(g-1))-1)/(g-1) + exp (-x) - 1)

theorem primitive_deriv (hg : 1 < g) (x : ℝ) :
    HasDerivAt (primitive A B g) (exp (-x) * excess A B x g) x := by
  have he : exp (x*(g-1)) = exp (-x) * exp (x*g) := by
    rw [←exp_add]
    congr 1
    ring
  have h := ((((hasDerivAt_id' x).mul_const (g-1)).exp.sub_const 1).div_const
    (g-1)).add (hasDerivAt_id' x).neg.exp
  convert (h.sub_const 1).const_mul (A/g-B) using 1
  rw [he,excess]
  have h₁ := zero_lt_one.trans hg
  have h₂ := sub_pos.mpr hg
  field_simp
  ring

theorem primitive_drop {h : ℝ} (hA : B < A) (hB : 0 < B) (hx : 0 < x)
    (hc : A*(exp x - 1) ≤ B*(exp x + 1)) (hg : 1 < g) (hgh : g < h) :
    primitive A B h x < primitive A B g x := by
  have hd (t : ℝ) := (primitive_deriv (A := A) (B := B) hg t).sub
    (primitive_deriv (A := A) (B := B) (hg.trans hgh) t)
  have h₀ (k : ℝ) : primitive A B k 0 = 0 := by simp [primitive]
  have hm : ∀ t ∈ Ioo 0 x, 0 < exp (-t)*excess A B t g - exp (-t)*excess A B t h := by
    intro t ht
    have hc' : A*(exp t - 1) ≤ B*(exp t + 1) := by
      linear_combination hc +
        (mul_le_mul_of_nonneg_left (exp_lt_exp.mpr ht.2).le (sub_nonneg.mpr hA.le))
    exact sub_pos.mpr (mul_lt_mul_of_pos_left
      (excess_drop (hB.trans hA) hB ht.1 hc' hg (hg.trans hgh) hgh) (exp_pos _))
  have hs := rise hx hd hm
  rw [h₀,h₀,sub_self] at hs
  exact sub_pos.mp hs

variable (a : Fluid) {d : ℝ}

theorem compression (hd : 0 ≤ d) :
    (a.K d - d/2)*(a.r d - 1) = d/2*(a.r d + 1) := by
  have h : (a.K d - d) * a.r d = a.K d :=
    mul_div_cancel₀ _ (sub_pos.mpr (a.K_gt hd)).ne'
  linear_combination h

theorem heat_split (hd : 0 ≤ d) :
    a.heat d = (a.s d - a.v d) * (d/2*(a.r d - 1) -
      a.r d * primitive (a.K d - d/2) (d/2) a.g.γ (log (a.r d))) := by
  have hr := a.r_pos hd
  have hg := sub_pos.mpr a.g.exponent
  have hp : (a.K d - d/2)/a.g.γ - d/2 = a.P := by
    have h := zero_lt_one.trans a.g.exponent
    rw [Fluid.K,Fluid.A,Fluid.B]
    field_simp
    ring
  have hm : (a.K d - d) * a.r d = a.K d :=
    mul_div_cancel₀ _ (sub_pos.mpr (a.K_gt hd)).ne'
  unfold Fluid.K Fluid.A Fluid.B at hm
  rw [a.formula hd,primitive,hp,mul_sub (log (a.r d)),mul_one,exp_sub,
    exp_log hr,exp_neg,exp_log hr,←Real.rpow_def_of_pos hr,mul_div_assoc]
  congr 1
  rw [div_eq_iff hg.ne', sub_mul, mul_assoc (a.r d), mul_assoc a.P, add_sub_assoc _ _ (1:ℝ),
    add_mul, div_mul_cancel₀ _ hg.ne', mul_left_comm (a.r d) a.P, mul_add (a.r d),
    mul_sub (a.r d), mul_div_cancel₀ _ hr.ne', ←mul_assoc (a.r d),
    mul_sub (a.r d), mul_inv_cancel₀ hr.ne']
  linear_combination -hm

end Caloric

/-- With common upstream density and secant modulus at a positive pressure
rise, the irreversible thermal flux strictly orders the exponents. -/
theorem caloric_strict {a b : Fluid} {d : ℝ} (hd : 0 < d) (hρ : a.ρ = b.ρ)
    (hk : a.K d = b.K d) (hg : a.g.γ < b.g.γ) : a.heat d < b.heat d := by
  have hr : a.r d = b.r d := by rw [Fluid.r,Fluid.r,hk]
  have hz : a.Z d = b.Z d := by rw [Fluid.Z,Fluid.Z,hρ,hk]
  have hs : a.s d = b.s d := by rw [Fluid.s,Fluid.s,hz,hρ]
  have hv : a.v d = b.v d := by rw [Fluid.v,Fluid.v,hz]
  have hA : d/2 < a.K d - d/2 := by linarith [a.K_gt hd.le]
  rw [Caloric.heat_split a hd.le,Caloric.heat_split b hd.le,←hr,←hs,←hv,←hk]
  apply mul_lt_mul_of_pos_left _ (sub_pos.mpr (a.faster hd.le))
  apply sub_lt_sub_left
  apply mul_lt_mul_of_pos_left _ (a.r_pos hd.le)
  refine Caloric.primitive_drop hA (half_pos hd) (log_pos (a.r_gt hd)) ?_ a.g.exponent hg
  rw [exp_log (a.r_pos hd.le)]
  exact (Caloric.compression a hd.le).le

end Kasumi.Impact
#print axioms Kasumi.Impact.Caloric.rise
#print axioms Kasumi.Impact.Caloric.exp_skew
#print axioms Kasumi.Impact.Caloric.exp_secant
#print axioms Kasumi.Impact.Caloric.margin
#print axioms Kasumi.Impact.Caloric.excess_drop
#print axioms Kasumi.Impact.Caloric.primitive_deriv
#print axioms Kasumi.Impact.Caloric.primitive_drop
#print axioms Kasumi.Impact.Caloric.compression
#print axioms Kasumi.Impact.Caloric.heat_split
#print axioms Kasumi.Impact.caloric_strict
