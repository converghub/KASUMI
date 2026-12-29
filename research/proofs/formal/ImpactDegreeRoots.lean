import ImpactDegreeContrast

/-! Small rational radicands for the calibrated three-point example. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Degree
open IntermediateField Module

variable {K L : FieldQ} {a b c u v x y z : ℝ}

theorem outside (n : ℕ) (h : ¬ IsSquare n) : Real.sqrt (n : ℝ) ∉ base := by
  rw [rat_iff]
  exact irrational_sqrt_natCast_iff.mpr h

theorem pair (n m : ℕ) (h : ¬ IsSquare (n*m)) :
    Real.sqrt (n:ℝ) * Real.sqrt (m:ℝ) ∉ base := by
  rw [←Real.sqrt_mul (by positivity),←Nat.cast_mul]
  exact outside _ h

theorem triple (n m k : ℕ) (h : ¬ IsSquare (n*m*k)) :
    Real.sqrt (n:ℝ) * Real.sqrt (m:ℝ) * Real.sqrt (k:ℝ) ∉ base := by
  rw [← Real.sqrt_mul (by positivity),←Nat.cast_mul]
  exact pair _ _ h

theorem nonsquare (n a : ℕ) (hl : a*a < n) (hh : n < (a+1)*(a+1)) : ¬ IsSquare n := by
  rintro ⟨b,hb⟩
  rcases le_or_gt b a with he|he
  · exact (Nat.ne_of_lt ((Nat.mul_le_mul he he).trans_lt hl)) hb.symm
  exact (Nat.ne_of_lt (hh.trans_le (Nat.mul_le_mul he he))) hb

theorem sqrt_sqr (n : ℕ) : Real.sqrt (n:ℝ)^2 ∈ base := by
  rw [Real.sq_sqrt (by positivity)]
  simpa using rat_mem base n

theorem three : Independent (Real.sqrt 2) (Real.sqrt 185) (Real.sqrt 6) := by
  change Independent (Real.sqrt ((2:ℕ):ℝ)) (Real.sqrt ((185:ℕ):ℝ)) (Real.sqrt ((6:ℕ):ℝ))
  exact ⟨sqrt_sqr _,sqrt_sqr _,sqrt_sqr _,
    outside _ (nonsquare _ 1 (by decide) (by decide)),
    outside _ (nonsquare _ 13 (by decide) (by decide)),
    outside _ (nonsquare _ 2 (by decide) (by decide)),
    pair _ _ (nonsquare _ 19 (by decide) (by decide)),
    pair _ _ (nonsquare _ 3 (by decide) (by decide)),
    pair _ _ (nonsquare _ 33 (by decide) (by decide)),
    triple _ _ _ (nonsquare _ 47 (by decide) (by decide))⟩

theorem independent_scale (h : Independent b c z) (hx : x ∈ base) (hy : y ∈ base)
    (hu : u ∈ base) (hx' : x ≠ 0) (hy' : y ≠ 0) (hu' : u ≠ 0) :
    Independent (x*b) (y*c) (u*z) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [mul_pow];exact base.mul_mem (base.pow_mem hx 2) h.b2
  · rw [mul_pow];exact base.mul_mem (base.pow_mem hy 2) h.c2
  · rw [mul_pow];exact base.mul_mem (base.pow_mem hu 2) h.z2
  · rw [scaled_iff hx hx'];exact h.b1
  · rw [scaled_iff hy hy'];exact h.c1
  · rw [scaled_iff hu hu'];exact h.z1
  · rw [mul_mul_mul_comm,scaled_iff (base.mul_mem hy hx) (mul_ne_zero hy' hx')];exact h.cb
  · rw [mul_mul_mul_comm,scaled_iff (base.mul_mem hu hx) (mul_ne_zero hu' hx')];exact h.zb
  · rw [mul_mul_mul_comm,scaled_iff (base.mul_mem hu hy) (mul_ne_zero hu' hy')];exact h.zc
  rw [show u*z*(y*c)*(x*b) = u*(y*(x*(z*c*b))) by ring,scaled_iff hu hu',
    scaled_iff hy hy',scaled_iff hx hx']
  exact h.zcb

end Kasumi.Impact.Envelope.Degree
#print axioms Kasumi.Impact.Envelope.Degree.outside
#print axioms Kasumi.Impact.Envelope.Degree.pair
#print axioms Kasumi.Impact.Envelope.Degree.triple
#print axioms Kasumi.Impact.Envelope.Degree.nonsquare
#print axioms Kasumi.Impact.Envelope.Degree.sqrt_sqr
#print axioms Kasumi.Impact.Envelope.Degree.three
#print axioms Kasumi.Impact.Envelope.Degree.independent_scale
