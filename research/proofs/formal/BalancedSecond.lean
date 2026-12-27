import BalancedNewton

noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

variable {xs ys : List ℝ} (hn : 2≤N) (hs : xs.length=N) (ht : ys.length=N)
    (hm : ∀ i, i<N → negatives xs i=negatives ys i)
include hn hs ht hm

theorem symmetrize :
    2*(negatives xs (N+2)-negatives ys (N+2))-
      2*negatives xs 1*(negatives xs (N+1)-negatives ys (N+1))+
      (coeffs xs 2+coeffs ys 2)*(negatives xs N-negatives ys N)+
      (negatives xs 2+negatives ys 2)*(coeffs xs N-coeffs ys N)=0 := by
  have h₁ := first_three hn hm xs
  have h₂ := first_three hn hm ys
  rw [coeff_one] at h₁
  rw [coeff_one,←hm 1 (by omega)] at h₂
  have hz (zs : List ℝ) (hl : zs.length=N) :
      convolution (negatives zs) (coeffs zs) (N+2)=0 := by
    rw [newton,above zs _ (by omega),mul_zero]
  linarith only [h₁,h₂,one_coeff hs ht hm (negatives xs),one_coeff hs ht hm (negatives ys),
    hz xs hs,hz ys ht]

theorem second_identity :
    4*N*(negatives xs (N+2)-negatives ys (N+2)) =
      ((N:ℝ)+2)*(2*negatives xs 1^2+negatives xs 2+negatives ys 2)*
      (negatives xs N-negatives ys N) := by
  have hc := two_coeff ys
  rw [←hm 1 (by omega)] at hc
  linear_combination
    2*N*symmetrize hn hs ht hm+
    4*negatives xs 1*beyond hn hs ht hm-
    (N:ℝ)*(negatives xs N-negatives ys N)*two_coeff xs-
    (N:ℝ)*(negatives xs N-negatives ys N)*hc-
    2*(negatives xs 2+negatives ys 2)*at_degree hn hm

omit hn hs ht hm in
theorem relocated_two (S : Train a) (x : ℝ) :
    negatives (relocated S.points x) 2 =
      S.points.length*x^2-2*x*powers S.points 1+powers S.points 2 := by
  rw [same_polynomial,mixed_next,mixed_next,mixed_next,mixed_zero,mixed_zero,mixed_zero,
    zero_power]
  ring

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.symmetrize
#print axioms Kasumi.Buried.Moment.Balanced.second_identity
#print axioms Kasumi.Buried.Moment.Balanced.relocated_two
