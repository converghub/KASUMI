import BuriedPoisson

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable (N : ℕ) (φ r : ℝ)

theorem kernel_sum (m : ℕ) :
    (∑ j ∈ range N, kernel r (theta N φ j) (m+1)) =
      N+2*(∑ k ∈ range m, r^(k+1)*(∑ j ∈ range N, harmonic (theta N φ j) (k+1))) +
        r^(m+1)*(∑ j ∈ range N, harmonic (theta N φ j) (m+1)) := by
  induction m with
  | zero =>
    simp only [kernel,harmonic_zero,pow_zero,zero_add,sum_range_zero,mul_zero,add_zero,
      sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul,mul_one]
  | succ m ih =>
    have he (x : ℝ) : kernel r x (m+2) = kernel r x (m+1)+
        r^(m+1)*harmonic x (m+1)+r^(m+2)*harmonic x (m+2) := rfl
    simp only [he,sum_add_distrib,←mul_sum]
    rw [ih,sum_range_succ (n:=m)]
    ring

theorem exact_quadrature (hN : 0 < N) :
    (∑ j ∈ range N, kernel r (theta N φ j) N) = N*(1+r^N*cos φ) := by
  cases N with
  | zero => omega
  | succ m =>
    rw [kernel_sum,sum_eq_zero (s:=range m)]
    · simp_rw [harmonic_end (m+1) φ hN]
      rw [sum_const,card_range,nsmul_eq_mul]
      ring
    intro i hi
    rw [cancel (m+1) φ _ (by omega) (by have := mem_range.mp hi; omega),mul_zero]

end Kasumi.Buried
#print axioms Kasumi.Buried.kernel_sum
#print axioms Kasumi.Buried.exact_quadrature
