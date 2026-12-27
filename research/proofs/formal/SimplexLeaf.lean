import SimplexIntegerMeans

/-! Floor at the lower affine mean and ceiling at the upper one.
All factors of p and the number of compressed coefficients are retained
until this single division. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {d p : ℕ}

def floorRatio (k p : ℕ) (r : ℤ × ℤ) := (r.1 * k) / (r.2 * p)
def ceilRatio (k p : ℕ) (r : ℤ × ℤ) := - ((-(r.1 * k)) / (r.2 * p))

theorem rounded_fraction (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ((a/b : ℤ) : ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((-((-a)/b) : ℤ) : ℝ) := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  constructor
  · apply (le_div_iff₀ hb').mpr
    exact_mod_cast Int.ediv_mul_le a hb.ne'
  · have h : (((-a)/b : ℤ) : ℝ) ≤ ((-a:ℤ):ℝ)/b := by
      apply (le_div_iff₀ hb').mpr
      exact_mod_cast Int.ediv_mul_le (-a) hb.ne'
    rw [Int.cast_neg,neg_div] at h
    rw [Int.cast_neg]
    linarith

theorem rounded_ratio (k : ℕ) (hp : 0 < p) {r : ℤ × ℤ} {z : ℝ} (hr : RatioValue r z) :
    (floorRatio k p r : ℝ) ≤ k*z/p ∧ k*z/p ≤ ceilRatio k p r := by
  have hb : 0 < r.2 * (p:ℤ) := mul_pos hr.1 (by exact_mod_cast hp)
  have he : (k:ℝ)*z/p = ((r.1*k:ℤ) : ℝ) / ((r.2*p:ℤ) : ℝ) := by
    rw [hr.2,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
      ← mul_div_assoc,div_div,mul_comm (k:ℝ)]
  rw [he]
  exact rounded_fraction _ hb

abbrev AffineRatios (d : ℕ) := (Side (Fin d) → ℤ) → ℤ × ℤ

def leafLow (f : Side (Fin d)) (J : AffineRatios d) (h : Row d p → ℤ) (a : ℤ) :=
  max (netLow f h) (floorRatio (faceRows f p).card p (J (translate h a)))

def leafHigh (f : Side (Fin d)) (J : AffineRatios d) (h : Row d p → ℤ) (b : ℤ) :=
  min (netHigh f h) (ceilRatio (faceRows f p).card p (J (translate h b)))

theorem rounded_leaf {J : AffineRatios d} {M : (Side (Fin d) → ℤ) → ℝ}
    (hm : ∀ v, RatioValue (J v) (M v)) {f : Side (Fin d)} {h : Row d (d+1) → ℤ}
    {a b : ℤ} (hb : Envelopes f h a b) :
    Bounds f M h (leafLow f J h a) (leafHigh f J h b) := by
  apply Bounds.outward (Bounds.affine hb)
  · rw [leafLow,Int.cast_max,lowerMean]
    exact max_le_max le_rfl (rounded_ratio _ (Nat.succ_pos d) (hm _)).1
  · rw [leafHigh,Int.cast_min,upperMean]
    exact min_le_min le_rfl (rounded_ratio _ (Nat.succ_pos d) (hm _)).2

theorem leaf_exists {J : AffineRatios d} {M : (Side (Fin d) → ℤ) → ℝ}
    (hm : ∀ v, RatioValue (J v) (M v)) {f : Side (Fin d)}
    (hf : (faceRows f (d+1)).Nonempty) (h : Row d (d+1) → ℤ) :
    ∃ a b, Envelopes f h a b ∧ Bounds f M h (leafLow f J h a) (leafHigh f J h b) := by
  obtain ⟨v,_,w,_,he⟩ := envelope_extrema f h hf
  exact ⟨_,_,he,rounded_leaf hm he⟩

end Kasumi.Simplex

#print axioms Kasumi.Simplex.rounded_fraction
#print axioms Kasumi.Simplex.rounded_ratio
#print axioms Kasumi.Simplex.rounded_leaf
#print axioms Kasumi.Simplex.leaf_exists
