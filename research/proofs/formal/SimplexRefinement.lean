import SimplexLeaf

/-! Integer proof witnesses for adaptive edge and triangle partitions.
Eight is the subdivision denominator. Each remaining level contributes
d+2 powers, including the relative measure of the child. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {d n : ℕ}

def radix (d n : ℕ) : ℤ := 8^((d+2)*n)
def guardScale (d n g : ℕ) : ℤ := 2^(g+3*((d+2)*n))

theorem radix_pos (d n : ℕ) : 0 < (radix d n : ℝ) := by
  unfold radix
  positivity

theorem radix_succ (d n : ℕ) {r u : ℤ} (hs : r+u = 8) :
    (radix d (n+1) : ℝ) = (radix d n : ℝ)*(splitDen (d+1) r u : ℝ) := by
  rw [radix,radix,splitDen,hs,Nat.mul_succ,pow_add,Int.cast_mul]

theorem guard_scale (d n g : ℕ) :
    (guardScale d n g : ℝ) = (radix d n : ℝ)*(((2:ℤ)^g : ℤ) : ℝ) := by
  rw [guardScale,radix,pow_add,pow_mul,mul_comm,Int.cast_mul]
  norm_num

theorem guard_positive (d n g : ℕ) : 0 < (guardScale d n g : ℝ) := by
  rw [guard_scale]
  exact mul_pos (radix_pos d n) (by positivity)

inductive Refined (f : Side (Fin d)) (J : AffineRatios d) :
    (Row d (d+1) → ℤ) → ℕ → ℤ → ℤ → Prop where
  | coarse (h n) :
      Refined f J h n (netLow f h * radix d n) (netHigh f h * radix d n)
  | affine {h a b} (hb : Envelopes f h a b) (n) :
      Refined f J h n (leafLow f J h a * radix d n) (leafHigh f J h b * radix d n)
  | cut {i j r u h n a b c e} (hi : i ≠ f) (hj : j ≠ f) (hne : i ≠ j)
      (hr : 0 < r) (hu : 0 < u) (hs : r+u = 8)
      (left : Refined f J (childNet i j r u h) n a b)
      (right : Refined f J (childNet j i u r h) n c e) :
      Refined f J h (n+1) (a+c) (b+e)

theorem sum_quotients (d n : ℕ) {r u : ℤ} (hs : r+u = 8) (a b : ℤ) :
    (((a:ℝ)/radix d n + (b:ℝ)/radix d n) / (splitDen (d+1) r u : ℝ)) =
      ((a+b:ℤ):ℝ) / radix d (n+1) := by
  rw [← add_div,div_div,radix_succ d n hs,Int.cast_add]

variable {f : Side (Fin d)} {M : (Side (Fin d) → ℤ) → ℝ} {J : AffineRatios d}
  {h : Row d (d+1) → ℤ} {a b : ℤ}

theorem refined_valid (hm : ∀ v, RatioValue (J v) (M v))
    (pass : Refined f J h n a b) :
    Bounds f M h ((a:ℝ)/radix d n) ((b:ℝ)/radix d n) := by
  induction pass with
  | coarse h n =>
    rw [Int.cast_mul,Int.cast_mul,mul_div_cancel_right₀ _ (radix_pos d n).ne',
      mul_div_cancel_right₀ _ (radix_pos d n).ne']
    exact Bounds.coarse h
  | affine hb n =>
    rw [Int.cast_mul,Int.cast_mul,mul_div_cancel_right₀ _ (radix_pos d n).ne',
      mul_div_cancel_right₀ _ (radix_pos d n).ne']
    exact rounded_leaf hm hb
  | @cut i j r u h n a b c e hi hj hne hr hu hs _ _ il ir =>
    rw [← sum_quotients d n hs,← sum_quotients d n hs]
    exact Bounds.cut hi hj hne hr hu il ir

theorem guarded_valid (hm : ∀ v, RatioValue (J v) (M v)) (g : ℕ)
    (pass : Refined f J (boostNet (2^g) h) n a b) :
    Bounds f M h ((a:ℝ)/guardScale d n g) ((b:ℝ)/guardScale d n g) := by
  rw [guard_scale,← div_div,← div_div]
  exact Bounds.rescale (by positivity) (refined_valid hm pass)

end Kasumi.Simplex

#print axioms Kasumi.Simplex.radix_pos
#print axioms Kasumi.Simplex.radix_succ
#print axioms Kasumi.Simplex.guard_scale
#print axioms Kasumi.Simplex.guard_positive
#print axioms Kasumi.Simplex.sum_quotients
#print axioms Kasumi.Simplex.refined_valid
#print axioms Kasumi.Simplex.guarded_valid
