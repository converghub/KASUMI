import ImpactOneBand

/-! The pressure location where an infinitesimal change of the
calibrated gas law has zero first-order effect. Differentiate the
release curve and its logarithmic slope in the unknown exponent. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set Real Filter Topology

def sensitivity (g h t : ℝ) :=
  (h/(1+g*h) + t/(1-g*t))/(2*g) -
    (Real.log (1+g*h)-Real.log (1-g*t))/(2*g^2) + t/(2*(1-g*t))

def tilt (g h t : ℝ) :=
  2/(g-1) * (h/(2*√(1+g*h)) + t*density g h t -
    (1-g*t)*(density g h t * sensitivity g h t)) - speed g h t/(g-1)

variable {a b c g h t : ℝ}

theorem at_pressure (p : Regime h g) (ht : t ≤ h) : 0 < 1-g*t :=
  sub_pos.mpr ((mul_le_mul_of_nonneg_left ht (bounds p).1.le).trans_lt p.upper)

theorem sensitivity_formula (p : Regime h g) (ht : t ≤ h) :
    HasDerivAt (fun j => logSlope j h t) (sensitivity g h t) g := by
  obtain ⟨hg,hp,_⟩ := bounds p
  have hz := at_pressure p ht
  have dg := hasDerivAt_id' g
  have hn := dg.const_mul 2
  have hl := ((dg.mul_const h).const_add 1).log hp.ne'
  have hr := ((dg.mul_const t).const_sub 1).log hz.ne'
  have k := mul_pos zero_lt_two hg
  apply ((hl.div hn k.ne').sub (((dg.add_const 1).div hn k.ne').mul hr)).congr_deriv
  unfold sensitivity
  field_simp
  ring

theorem tilt_formula (p : Regime h g) (ht : t ≤ h) :
    HasDerivAt (fun j => speed j h t) (tilt g h t) g := by
  have hp := (bounds p).2.1
  have hg := sub_pos.mpr p.lower
  have dg := hasDerivAt_id' g
  have hd := (sensitivity_formula p ht).exp
  have hs := ((dg.mul_const h).const_add 1).sqrt hp.ne'
  have hu := (hasDerivAt_const g (2 : ℝ)).div (dg.sub_const 1) hg.ne'
  apply (hu.mul (hs.sub (((dg.mul_const t).const_sub 1).mul hd))).congr_deriv
  unfold tilt speed density
  field_simp
  ring

theorem sensitivity_deriv (p : Regime h g) (ht : t ≤ h) :
    HasDerivAt (sensitivity g h) ((1+t)/(2*(1-g*t)^2)) t := by
  have hg := (bounds p).1
  have ha := at_pressure p ht
  have h₂ := mul_pos zero_lt_two ha
  have dt := hasDerivAt_id' t
  have de := (dt.const_mul g).const_sub 1
  have k := ((dt.div de ha.ne').const_add (h/(1+g*h))).div_const (2*g)
  have j := ((de.log ha.ne').const_sub (Real.log (1+g*h))).div_const (2*g^2)
  apply ((k.sub j).add (dt.div (de.const_mul 2) h₂.ne')).congr_deriv
  field_simp
  ring

theorem tilt_deriv (p : Regime h g) (ht : t ≤ h) :
    HasDerivAt (tilt g h) (density g h t*sensitivity g h t) t := by
  have hg := sub_pos.mpr p.lower
  have ha := at_pressure p ht
  have dt := hasDerivAt_id' t
  have df := (log_deriv h p.lower ha).exp
  have ds := (speed_deriv h p.lower ha).div_const (g-1)
  have e := ((dt.const_mul g).const_sub 1).mul (df.mul (sensitivity_deriv p ht))
  apply (((((dt.mul df).const_add (h/(2*√(1+g*h)))).sub e).const_mul (2/(g-1))).sub
    ds).congr_deriv
  unfold density
  field_simp
  ring

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.at_pressure
#print axioms Kasumi.Impact.Echo.sensitivity_formula
#print axioms Kasumi.Impact.Echo.tilt_formula
#print axioms Kasumi.Impact.Echo.sensitivity_deriv
#print axioms Kasumi.Impact.Echo.tilt_deriv
