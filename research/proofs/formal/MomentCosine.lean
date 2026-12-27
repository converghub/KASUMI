import MomentDistribution

noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

theorem oriented (hn : 2≤N) (hp : Pair N S T) (hg : inverse T ≤ inverse S) :
    orientation S T N=|lastGap N S T| := by
  have he : 0≤orientation S T N := (signed_equiv hn hp).2.mpr hg
  rw [←abs_of_nonneg he,orientation,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]

theorem cosine_oriented (hb : b.lo<b.hi) (hn : 2≤N) :
    orientation (ringTrain b N 0) (ringTrain b N Real.pi) N=amplitude b N := by
  rw [oriented hn (pair_ring b hn) (ring_larger hb hn).le,last_ring (by omega)]

theorem cosine_mass (hb : b.lo<b.hi) (hn : 2≤N) : 0<amplitude b N := by
  rw [←cosine_oriented hb hn]
  exact (signed_equiv hn (pair_ring b hn)).1.mpr (ring_larger hb hn)

theorem cosine_mean (b : Range) (hn : 2≤N) (φ : ℝ) :
    mean (ringTrain b N φ)=midpoint b := by
  have hc := cancel N φ 1 (by omega) (by omega)
  simp only [harmonic,Nat.cast_one,one_mul] at hc
  rw [mean,ring_count]
  change testSum (grid N φ (midpoint b) (-span b)) (fun p => p^1) / N=_
  rw [grid_sum]
  simp only [pow_one,sum_add_distrib,←Finset.mul_sum,hc,sum_const,card_range,
    nsmul_eq_mul,mul_zero,add_zero]
  field_simp

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.oriented
#print axioms Kasumi.Buried.Moment.cosine_oriented
#print axioms Kasumi.Buried.Moment.cosine_mass
#print axioms Kasumi.Buried.Moment.cosine_mean
