import SimplexDuffy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact one-dimensional real integrals. The moment functional from
the polynomial lifting can now be compared with iterated integrals over
the actual reference triangle and tetrahedron, without quadrature. -/
noncomputable section
namespace Kasumi.Simplex
open Finset intervalIntegral

theorem unit_beta (a : ℕ) : betaMoment 1 a 0 = 1 / ((a:ℝ)+1) := by
  rw [beta_one,fact_one,mul_one,add_zero,Nat.add_comm,fact_succ]
  field_simp [fact_nonzero]
  ring

theorem integrate_power (a : ℕ) (r : ℝ) :
    (∫ t in (0 : ℝ)..r, t ^ a) = r ^ (a+1) / ((a:ℝ)+1) := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => t^(a+1) / ((a:ℝ)+1)) (x^a) x := by
    have h := (hasDerivAt_pow (a+1) x).div_const ((a:ℝ)+1)
    convert h using 1
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    field_simp
  have he := integral_eq_sub_of_hasDerivAt (a := 0) (b := r)
    (f' := fun t : ℝ => t ^ a) (fun t _ => hd t)
    ((continuous_id.pow a).intervalIntegrable _ _)
  simpa using he

theorem integrate_beta (a b : ℕ) (r : ℝ) :
    (∫ t in (0 : ℝ)..r, t ^ a * (r-t)^b) = r^(a+b+1) * betaMoment 1 a b := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero,mul_one,add_zero,integrate_power,unit_beta]
    ring
  | succ b ih =>
    have he : (fun t : ℝ => t ^ a * (r-t)^(b+1)) = fun t =>
        r*(t ^ a * (r-t)^b) - t ^ (a+1) * (r-t)^b := by
      funext t
      rw [pow_succ,pow_succ]
      ring
    have h₁ : Continuous (fun t : ℝ => r*(t ^ a * (r-t)^b)) := by continuity
    have h₂ : Continuous (fun t : ℝ => t ^ (a+1) * (r-t)^b) := by continuity
    rw [he,integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
      integral_const_mul,ih,ih,← beta_step one_ne_zero]
    rw [show a+(b+1)+1 = a+b+1+1 by omega,show a+1+b+1 = a+b+1+1 by omega,
      pow_succ _ (a+b+1)]
    ring

theorem integrate_two (a b : ℕ) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1-x), x ^ a * y ^ b) =
      fact a * fact b / fact (2+a+b) := by
  simp only [integral_const_mul,integrate_power,div_eq_mul_inv,← mul_assoc]
  rw [integral_mul_const,integrate_beta,beta_one,one_pow,one_mul,
    show 1+a+(b+1) = 2+a+b by omega,fact_succ b]
  field_simp [fact_nonzero]
  ring

theorem integrate_two_cap (a b : ℕ) (r : ℝ) :
    (∫ y in (0 : ℝ)..r, ∫ z in (0 : ℝ)..(r-y), y ^ a * z ^ b) =
      r^(a+b+2) * (fact a * fact b / fact (2+a+b)) := by
  simp only [integral_const_mul,integrate_power,div_eq_mul_inv,← mul_assoc]
  rw [integral_mul_const,integrate_beta,beta_one,
    show 1+a+(b+1) = 2+a+b by omega,fact_succ b,
    show a+(b+1)+1 = a+b+2 by omega]
  field_simp [fact_nonzero]
  ring

theorem integrate_three (a b c : ℕ) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1-x),
      ∫ z in (0 : ℝ)..(1-x-y), x^a * (y^b * z^c)) =
      fact a * fact b * fact c / fact (3+a+b+c) := by
  have he (x : ℝ) :
      (∫ y in (0 : ℝ)..(1-x), ∫ z in (0 : ℝ)..(1-x-y), x^a * (y^b * z^c)) =
      x^a * ((1-x)^(b+c+2) * (fact b * fact c / fact (2+b+c))) := by
    simp only [integral_const_mul]
    rw [← integrate_two_cap]
    simp only [integral_const_mul]
  simp only [he]
  simp only [← mul_assoc]
  rw [integral_mul_const,integrate_beta,beta_one,one_pow,one_mul,
    show 1+a+(b+c+2) = 3+a+b+c by omega,show b+c+2 = 2+b+c by omega]
  field_simp [fact_nonzero]
  ring

end Kasumi.Simplex

#print axioms Kasumi.Simplex.unit_beta
#print axioms Kasumi.Simplex.integrate_power
#print axioms Kasumi.Simplex.integrate_beta
#print axioms Kasumi.Simplex.integrate_two
#print axioms Kasumi.Simplex.integrate_two_cap
#print axioms Kasumi.Simplex.integrate_three
