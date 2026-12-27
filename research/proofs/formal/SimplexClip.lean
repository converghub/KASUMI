import SimplexSideIntegral

/-! Exact moments of a clipped affine function on an interval. The
endpoints may be in either order. Coincident endpoints are treated
without division by the slope. -/
noncomputable section
namespace Kasumi.Simplex
open intervalIntegral

def clipPower (n : ℕ) (x : ℝ) := (max 0 x)^n
def mixLine (a b x : ℝ) := (b-a)*x + a

def clipMean (n : ℕ) (a b : ℝ) :=
  if a = b then clipPower n a else
  (clipPower (n+1) b - clipPower (n+1) a) / (((n:ℝ)+1)*(b-a))

theorem clip_cont (n : ℕ) : Continuous (clipPower n) :=
  (continuous_const.max continuous_id).pow n

theorem clip_line_cont (n : ℕ) (a b : ℝ) :
    Continuous (fun x => clipPower n (mixLine a b x)) :=
  (clip_cont n).comp ((continuous_const.mul continuous_id).add continuous_const)

theorem clip_primitive {n : ℕ} (hn : n ≠ 0) (r : ℝ) :
    (∫ t in (0:ℝ)..r, clipPower n t) = clipPower (n+1) r / ((n:ℝ)+1) := by
  rcases le_total 0 r with hr|hr
  · have he : Set.EqOn (clipPower n) (fun t => t^n) (Set.uIcc 0 r) := by
      rw [Set.uIcc_of_le hr]
      intro t ht
      rw [clipPower,max_eq_right ht.1]
    rw [integral_congr he,integrate_power,clipPower,max_eq_right hr]
  · have he : Set.EqOn (clipPower n) (fun _ => 0) (Set.uIcc 0 r) := by
      rw [Set.uIcc_of_ge hr]
      intro t ht
      rw [clipPower,max_eq_left ht.2,zero_pow hn]
    rw [integral_congr he,integral_zero,clipPower,max_eq_left hr,zero_pow (Nat.succ_ne_zero _),
      zero_div]

theorem clip_difference {n : ℕ} (hn : n ≠ 0) (a b : ℝ) :
    (∫ t in a..b, clipPower n t) =
      (clipPower (n+1) b - clipPower (n+1) a)/((n:ℝ)+1) := by
  have he := integral_add_adjacent_intervals
    (μ := MeasureTheory.volume) ((clip_cont n).intervalIntegrable 0 a)
    ((clip_cont n).intervalIntegrable a b)
  rw [clip_primitive hn,clip_primitive hn] at he
  rw [sub_div]
  exact eq_sub_of_add_eq' he

theorem clip_linear {n : ℕ} (hn : n ≠ 0) {s : ℝ} (hs : s ≠ 0) (a r : ℝ) :
    (∫ t in (0:ℝ)..r, clipPower n (s*t+a)) =
      (clipPower (n+1) (s*r+a) - clipPower (n+1) a) / (((n:ℝ)+1)*s) := by
  rw [integral_comp_mul_add _ hs,mul_zero,zero_add,clip_difference hn,smul_eq_mul,inv_mul_eq_div,div_div]

theorem clip_mean {n : ℕ} (hn : n ≠ 0) (a b : ℝ) :
    (∫ x in (0:ℝ)..1, clipPower n (mixLine a b x)) = clipMean n a b := by
  by_cases h : a = b
  · simp [h,mixLine,clipMean,integral_const]
  rw [clipMean,if_neg h]
  unfold mixLine
  rw [clip_linear hn (sub_ne_zero.mpr (Ne.symm h)),mul_one,sub_add_cancel]

theorem clip_first (a b : ℝ) :
    (∫ x in (0:ℝ)..1, max 0 (mixLine a b x)) = clipMean 1 a b := by
  simpa only [clipPower,pow_one] using clip_mean (n := 1) one_ne_zero a b

theorem clip_power_identity (x : ℝ) : x * max 0 x = clipPower 2 x := by
  unfold clipPower
  rcases le_total 0 x with h|h
  · rw [max_eq_right h,pow_two]
  · rw [max_eq_left h,mul_zero,pow_two,mul_zero]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.clip_cont
#print axioms Kasumi.Simplex.clip_line_cont
#print axioms Kasumi.Simplex.clip_primitive
#print axioms Kasumi.Simplex.clip_difference
#print axioms Kasumi.Simplex.clip_linear
#print axioms Kasumi.Simplex.clip_mean
#print axioms Kasumi.Simplex.clip_first
#print axioms Kasumi.Simplex.clip_power_identity
