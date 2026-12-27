import CaseForceCell
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! Exact barycentric moments on the reference triangle. -/
noncomputable section
namespace Kasumi.CaseForce.Patch
open intervalIntegral

/-- An integer-exponent beta integral, with the orientation of the interval
retained. The upper endpoint is arbitrary for use inside iterated integrals. -/
theorem betaSegment (h : ℝ) (p q : ℕ) :
    (∫ y in (0:ℝ)..h, (h-y)^p*y^q) =
      h^(p+q+1) * p.factorial * q.factorial / (p+q+1).factorial := by
  induction q generalizing p with
  | zero =>
    have P : (p:ℝ)+1 ≠ 0 := by positivity
    have hd (y : ℝ) : HasDerivAt (fun u => -(h-u)^(p+1) / ((p:ℝ)+1))
        ((h-y)^p*y^0) y := by
      have k := ((((hasDerivAt_id' y).const_sub h).pow (p+1)).neg.div_const ((p:ℝ)+1))
      convert k using 1
      simp only [Nat.cast_succ,Nat.add_sub_cancel,pow_zero]
      field_simp
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((show Continuous (fun y : ℝ => (h-y)^p*y^0) by fun_prop).intervalIntegrable _ _)]
    simp only [sub_self,zero_pow (Nat.succ_ne_zero _),neg_zero,zero_div,sub_zero,zero_sub,
      neg_div,neg_neg,Nat.add_zero,Nat.factorial_zero,Nat.cast_one,mul_one,Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_succ]
    have hf : (p.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero p
    field_simp
    ring
  | succ q ih =>
    let f := fun y : ℝ => (h-y)^p*y^(q+1)
    let g := fun y : ℝ => (h-y)^(p+1)*y^q
    have hf : Continuous f := by unfold f; fun_prop
    have hg : Continuous g := by unfold g; fun_prop
    have hd (y : ℝ) : HasDerivAt (fun u => (h-u)^(p+1)*u^(q+1))
        (g y*((q:ℝ)+1) - f y*((p:ℝ)+1)) y := by
      have k := (((hasDerivAt_id' y).const_sub h).pow (p+1)).mul (hasDerivAt_pow (q+1) y)
      convert k using 1
      simp only [Nat.cast_succ,Nat.add_sub_cancel,f,g]
      ring
    have e := integral_eq_sub_of_hasDerivAt (a:=0) (b:=h) (fun y _ => hd y)
      (((hg.mul continuous_const).sub (hf.mul continuous_const)).intervalIntegrable _ _)
    rw [integral_sub ((hg.mul continuous_const).intervalIntegrable _ _)
        ((hf.mul continuous_const).intervalIntegrable _ _),integral_mul_const,integral_mul_const] at e
    simp only [f,g,sub_self,zero_pow (Nat.succ_ne_zero _),zero_mul,mul_zero,sub_zero,sub_eq_zero] at e
    rw [ih,show p+1+q=p+q.succ by omega] at e
    apply mul_right_cancel₀ (show (p:ℝ)+1 ≠ 0 by positivity)
    rw [←e, Nat.factorial_succ p, Nat.factorial_succ q]
    simp only [Nat.succ_eq_add_one,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring

/-- The simplex integral follows from two beta integrals. No numerical
quadrature or positivity of the node coordinates is assumed. -/
theorem baryMoment (p q r : ℕ) :
    (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..(1-x), (1-x-y)^p*y^r*x^q) =
      (p.factorial:ℝ)*q.factorial*r.factorial / (p+q+r+2).factorial := by
  simp_rw [integral_mul_const,betaSegment]
  let a := (p.factorial:ℝ) * r.factorial / (p+r+1).factorial
  have e (x : ℝ) :
      (1-x)^(p+r+1)*p.factorial*r.factorial/(p+r+1).factorial*x^q =
      ((1-x)^(p+r+1)*x^q)*a := by unfold a; ring
  simp_rw [e]
  rw [integral_mul_const,betaSegment,one_pow,show p+r+1+q+1=p+q+r+2 by omega]
  unfold a
  have h₁ : ((p+r+1).factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h₂ : ((p+q+r+2).factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp
  ring

end Kasumi.CaseForce.Patch
#print axioms Kasumi.CaseForce.Patch.betaSegment
#print axioms Kasumi.CaseForce.Patch.baryMoment
