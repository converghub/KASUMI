import ImpactDual
import Mathlib.Tactic.LinearCombination

/-! Finite cost tests for positive dependences of one, two or three planar rows.
The three-row test uses cyclic cofactors. In rank one the entire cost is a
positive combination of two opposite-pair costs, after removing zero rows. -/

namespace Kasumi.Impact.Envelope.Price

variable {ι : Type*}

/-- Oriented area of two row vectors. -/
def det (a b : ι → ℝ) (i j : ι) : ℝ := a i * b j - b i * a j

/-- Euclidean inner product of two row vectors. -/
def dot (a b : ι → ℝ) (i j : ι) : ℝ := a i * a j + b i * b j

/-- A zero row, a pair in opposite directions, or three rows with positive
cyclic cofactors must have strictly positive combined cost. Ordering all
triples includes the reversed orientation. -/
def Checks (a b c : ι → ℝ) : Prop :=
  (∀ i, a i = 0 → b i = 0 → 0 < c i) ∧
  (∀ i j, det a b i j = 0 → dot a b i j < 0 →
    0 < -dot a b i j * c i + dot a b i i * c j) ∧
  (∀ i j k, 0 < det a b j k → 0 < det a b k i → 0 < det a b i j →
    0 < det a b j k * c i + det a b k i * c j + det a b i j * c k)

variable {a b c : ι → ℝ} {i j k : ι} {u v w : ℝ}

theorem dot_positive (hi : ¬ (a i = 0 ∧ b i = 0)) : 0 < dot a b i i := by
  unfold dot
  by_cases ha : a i = 0
  · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _)
      (mul_self_pos.mpr fun hb => hi ⟨ha, hb⟩)
  exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr ha) (mul_self_nonneg _)

/-- Feasible affine rows pass every cost test since the weighted slopes vanish. -/
theorem checks_of_prices {P T : ℝ} (h : ∀ i, 0 < c i + P * a i + T * b i) :
    Checks a b c := by
  refine ⟨fun i ha hb => ?_, fun i j hd hs => ?_, fun i j k hi hj hk => ?_⟩
  · simpa only [ha, hb, mul_zero, add_zero] using h i
  · have hn : 0 < dot a b i i := by
      apply dot_positive
      rintro ⟨ha,hb⟩
      simp [dot, ha, hb] at hs
    have hp := add_pos (mul_pos (neg_pos.mpr hs) (h i)) (mul_pos hn (h j))
    unfold det at hd
    unfold dot at hp ⊢
    linear_combination hp + (T * a i - P * b i) * hd
  · have hp := add_pos (add_pos (mul_pos hi (h i)) (mul_pos hj (h j))) (mul_pos hk (h k))
    unfold det at hp ⊢
    linear_combination hp

/-- A two-row dependence is either supported on zero rows or proportional
to the coefficients of the opposite-pair test. -/
theorem pair_cost (h : Checks a b c) (hu : 0 < u) (hv : 0 < v)
    (ha : u * a i + v * a j = 0) (hb : u * b i + v * b j = 0) :
    0 < u * c i + v * c j := by
  by_cases hi : a i = 0 ∧ b i = 0
  · rw [hi.1, mul_zero, zero_add] at ha
    rw [hi.2, mul_zero, zero_add] at hb
    exact add_pos (mul_pos hu (h.1 i hi.1 hi.2))
      (mul_pos hv (h.1 j ((mul_eq_zero.mp ha).resolve_left hv.ne')
        ((mul_eq_zero.mp hb).resolve_left hv.ne')))
  have hn := dot_positive hi
  have hd : det a b i j = 0 := by
    apply (mul_eq_zero.mp (show v * det a b i j = 0 from ?_)).resolve_left hv.ne'
    unfold det
    linear_combination a i * hb - b i * ha
  have he : u * dot a b i i + v * dot a b i j = 0 := by
    unfold dot
    linear_combination a i * ha + b i * hb
  have hs : dot a b i j < 0 :=
    neg_of_mul_neg_right (by linarith only [he, mul_pos hu hn] : v * dot a b i j < 0) hv.le
  apply (mul_pos_iff_of_pos_left hn).mp
  linear_combination (mul_pos hv (h.2.1 i j hd hs)) - c i * he

/-- Taking determinants of the dependence with each of two rows computes
all three weights up to a common factor. -/
theorem cofactor_identity (ha : u * a i + v * a j + w * a k = 0)
    (hb : u * b i + v * b j + w * b k = 0) :
    w * det a b j k = u * det a b i j ∧ w * det a b k i = v * det a b i j := by
  unfold det
  constructor
  · linear_combination a j * hb - b j * ha
  · linear_combination b i * ha - a i * hb

theorem oriented_cost (h : Checks a b c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (ha : u * a i + v * a j + w * a k = 0) (hb : u * b i + v * b j + w * b k = 0)
    (hd : 0 < det a b i j) : 0 < u * c i + v * c j + w * c k := by
  obtain ⟨hi,hj⟩ := cofactor_identity ha hb
  have hi' : 0 < det a b j k := (mul_pos_iff_of_pos_left hw).mp (hi.symm ▸ mul_pos hu hd)
  have hj' : 0 < det a b k i := (mul_pos_iff_of_pos_left hw).mp (hj.symm ▸ mul_pos hv hd)
  apply (mul_pos_iff_of_pos_left hd).mp
  linear_combination (mul_pos hw (h.2.2 i j k hi' hj' hd)) + c i * hi + c j * hj

/-- Each nonzero row in a positive three-row dependence has a negative
inner product with at least one of the other rows. -/
theorem negative_neighbor (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (ha : u * a i + v * a j + w * a k = 0) (hb : u * b i + v * b j + w * b k = 0)
    (hi : ¬ (a i = 0 ∧ b i = 0)) : dot a b i j < 0 ∨ dot a b i k < 0 := by
  have hz : u * dot a b i i + v * dot a b i j + w * dot a b i k = 0 := by
    unfold dot
    linear_combination a i * ha + b i * hb
  by_contra! h
  exact (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos hu (dot_positive hi))
    (mul_nonneg hv.le h.1)) (mul_nonneg hw.le h.2)).ne' hz

/-- In rank one, resolve a dependence at the row opposite to both others. -/
theorem opposite_cost (h : Checks a b c) (hv : 0 < v) (hw : 0 < w)
    (ha : u * a i + v * a j + w * a k = 0) (hb : u * b i + v * b j + w * b k = 0)
    (hij : det a b i j = 0) (hik : det a b i k = 0)
    (hs : dot a b i j < 0) (ht : dot a b i k < 0) :
    0 < u * c i + v * c j + w * c k := by
  have hn : 0 < dot a b i i := by
    apply dot_positive
    rintro ⟨hi,hi'⟩
    simp [dot, hi, hi'] at hs
  have hz : u * dot a b i i + v * dot a b i j + w * dot a b i k = 0 := by
    unfold dot
    linear_combination a i * ha + b i * hb
  apply (mul_pos_iff_of_pos_left hn).mp
  linear_combination (mul_pos hv (h.2.1 i j hij hs)) +
    (mul_pos hw (h.2.1 i k hik ht)) - c i * hz

theorem det_swap (a b : ι → ℝ) (i j : ι) : det a b i j = -det a b j i := by
  unfold det
  ring

theorem dot_swap (a b : ι → ℝ) (i j : ι) : dot a b i j = dot a b j i := by
  unfold dot
  ring

/-- The zero-determinant case also covers a repeated row or a zero row. -/
theorem collinear_cost (h : Checks a b c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (ha : u * a i + v * a j + w * a k = 0) (hb : u * b i + v * b j + w * b k = 0)
    (hij : det a b i j = 0) : 0 < u * c i + v * c j + w * c k := by
  by_cases hi : a i = 0 ∧ b i = 0
  · rw [hi.1, mul_zero, zero_add] at ha
    rw [hi.2, mul_zero, zero_add] at hb
    rw [add_assoc]
    exact add_pos (mul_pos hu (h.1 i hi.1 hi.2)) (pair_cost h hv hw ha hb)
  by_cases hj : a j = 0 ∧ b j = 0
  · rw [hj.1, mul_zero, add_zero] at ha
    rw [hj.2, mul_zero, add_zero] at hb
    rw [add_right_comm]
    exact add_pos (pair_cost h hu hw ha hb) (mul_pos hv (h.1 j hj.1 hj.2))
  by_cases hk : a k = 0 ∧ b k = 0
  · rw [hk.1, mul_zero, add_zero] at ha
    rw [hk.2, mul_zero, add_zero] at hb
    exact add_pos (pair_cost h hu hv ha hb) (mul_pos hw (h.1 k hk.1 hk.2))
  obtain ⟨hjk,hki⟩ := cofactor_identity ha hb
  rw [hij, mul_zero] at hjk hki
  have djk := (mul_eq_zero.mp hjk).resolve_left hw.ne'
  have dki := (mul_eq_zero.mp hki).resolve_left hw.ne'
  have ha' : v * a j + w * a k + u * a i = 0 := by linarith only [ha]
  have hb' : v * b j + w * b k + u * b i = 0 := by linarith only [hb]
  have ha'' : w * a k + u * a i + v * a j = 0 := by linarith only [ha]
  have hb'' : w * b k + u * b i + v * b j = 0 := by linarith only [hb]
  by_cases hs : dot a b i j < 0
  · rcases negative_neighbor hw hu hv ha'' hb'' hk with ht | ht
    · exact opposite_cost h hv hw ha hb hij (by rw [det_swap, dki, neg_zero]) hs
        (by rwa [dot_swap])
    have hp := opposite_cost h hw hu ha' hb' djk (by rw [det_swap, hij, neg_zero])
      (by rwa [dot_swap]) (by rwa [dot_swap])
    linarith only [hp]
  have ht := (negative_neighbor hu hv hw ha hb hi).resolve_left hs
  have hr := (negative_neighbor hv hw hu ha' hb' hj).resolve_right (by rwa [dot_swap])
  have hp := opposite_cost h hu hv ha'' hb'' dki (by rw [det_swap, djk, neg_zero])
    (by rwa [dot_swap]) (by rwa [dot_swap])
  linarith only [hp]

/-- Every positive three-row dependence passes the cost test, regardless
of orientation, degeneracy or multiplicity. -/
theorem triple_cost (h : Checks a b c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (ha : u * a i + v * a j + w * a k = 0) (hb : u * b i + v * b j + w * b k = 0) :
    0 < u * c i + v * c j + w * c k := by
  rcases lt_trichotomy (det a b i j) 0 with hd | hd | hd
  · rw [add_comm (u * a i)] at ha
    rw [add_comm (u * b i)] at hb
    rw [add_comm (u * c i)]
    exact oriented_cost h hv hu hw ha hb (by rwa [det_swap, neg_pos])
  · exact collinear_cost h hu hv hw ha hb hd
  exact oriented_cost h hu hv hw ha hb hd

end Kasumi.Impact.Envelope.Price

#print axioms Kasumi.Impact.Envelope.Price.dot_positive
#print axioms Kasumi.Impact.Envelope.Price.checks_of_prices
#print axioms Kasumi.Impact.Envelope.Price.pair_cost
#print axioms Kasumi.Impact.Envelope.Price.cofactor_identity
#print axioms Kasumi.Impact.Envelope.Price.oriented_cost
#print axioms Kasumi.Impact.Envelope.Price.negative_neighbor
#print axioms Kasumi.Impact.Envelope.Price.opposite_cost
#print axioms Kasumi.Impact.Envelope.Price.det_swap
#print axioms Kasumi.Impact.Envelope.Price.dot_swap
#print axioms Kasumi.Impact.Envelope.Price.collinear_cost
#print axioms Kasumi.Impact.Envelope.Price.triple_cost
