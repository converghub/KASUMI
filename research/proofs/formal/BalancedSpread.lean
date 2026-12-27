import BalancedMomentArea

/-! The pooled variance is half the squared half-width also for two cells, where the individual variances differ. -/
noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

theorem cosine_square (b : Range) (hn : 2≤N) (φ : ℝ) :
    2*powers (ringTrain b N φ).points 2=
    N*(2*midpoint b^2+span b^2)+span b^2*(∑ j∈Finset.range N, harmonic (theta N φ j) 2) := by
  have he (x : ℝ) : 2*(midpoint b+ -span b*Real.cos x)^2=
      (2*midpoint b^2+span b^2)+(-4*midpoint b*span b)*harmonic x 1+span b^2*harmonic x 2 := by
    simp only [harmonic,Nat.cast_one,one_mul,Nat.cast_ofNat,Real.cos_two_mul]
    ring
  rw [powers,ringTrain,grid_sum,Finset.mul_sum]
  simp only [he,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    cancel N φ 1 (by omega) (by omega),mul_zero,add_zero]
  ring

theorem cosine_square_sum (hn : 2≤N) :
    (∑ j∈Finset.range N, harmonic (theta N 0 j) 2)+
    (∑ j∈Finset.range N, harmonic (theta N Real.pi j) 2)=0 := by
  rcases hn.eq_or_lt with rfl|h
  · simp [harmonic_end 2 _ (by decide)]
  rw [cancel _ _ _ (by omega) h,cancel _ _ _ (by omega) h,add_zero]

theorem pooled (b : Range) (hn : 2≤N) :
    totalSquare (ringTrain b N 0) (ringTrain b N Real.pi)=N*(2*midpoint b^2+span b^2) := by
  unfold totalSquare
  linear_combination
    (cosine_square b hn 0+cosine_square b hn Real.pi+span b^2*cosine_square_sum hn)/2

theorem pooled_variance (b : Range) (hn : 2≤N) :
    variance (ringTrain b N 0) (ringTrain b N Real.pi)=span b^2/2 := by
  rw [variance,pooled b hn,ring_count,cosine_mean b hn]
  have hn' : (N:ℝ) ≠ 0 := by positivity
  field_simp
  ring

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.cosine_square
#print axioms Kasumi.Buried.Moment.Balanced.cosine_square_sum
#print axioms Kasumi.Buried.Moment.Balanced.pooled
#print axioms Kasumi.Buried.Moment.Balanced.pooled_variance
