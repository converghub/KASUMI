import DeepFloorKurtosis

noncomputable section
namespace Kasumi.Grid.Deep.Spread
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
variable {I : Type} [DecidableEq I] {U : Finset I} {p : ℕ} {f : I → ℝ}


/- A lower bound for mean absolute deviation around any real prediction. -/
omit [DecidableEq I] in
theorem interpolate (U : Finset I) (x : I → ℝ) (t : ℝ) (h : ∑ i ∈ U, x i = 0) :
    (∑ i ∈ U, x i ^ 2)^4 ≤
      (∑ i ∈ U, x i ^ 4)*((∑ i ∈ U, x i ^ 2)+U.card*t^2)*(∑ i ∈ U, |x i-t|)^2 := by
  have h1 := sum_sq_le_sum_mul_sum_of_sq_eq_mul U
    (r:=fun i => x i*(x i-t))
    (f:=fun i => x i^2*|x i-t|) (g:=fun i => |x i-t|)
    (fun _ _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)) (fun _ _ => abs_nonneg _)
    (fun i _ => by rw [mul_pow,mul_assoc,← sq, sq_abs])
  have h2 := sum_mul_sq_le_sq_mul_sq U (fun i => x i^2) (fun i => |x i-t|)
  have h3 : (∑ i ∈ U, x i*(x i-t)) = ∑ i ∈ U, x i^2 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,h,zero_mul,sub_zero,sq]
  have h4 : (∑ i ∈ U, |x i-t|^2) = (∑ i ∈ U, x i^2) + U.card*t^2 := by
    simp only [sq_abs,sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,h,
      mul_zero,zero_mul,sub_zero,sum_const,nsmul_eq_mul]
  rw [h3] at h1
  rw [h4] at h2
  simp only [← pow_mul,show 2*2=4 by decide] at h2
  have h5 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  rw [mul_pow,← pow_mul,show 2*2=4 by decide] at h5
  exact h5.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))

theorem estimate {D Z M V b t S : ℝ} (hd : 0 ≤ D) (hm : 0 ≤ M) (hs : 0 ≤ S)
    (ht : M*|t| ≤ D)
    (hb : b^2 ≤ 11/200*S) (h2 : 47/200*S*M ≤ Z) (h4 : V ≤ 81/100*S*Z)
    (hh : Z^4 ≤ V*(Z+M*t^2)*D^2) : M*b ≤ D := by
  by_contra! hl
  have hm' : 0 < M := lt_of_le_of_ne hm (by intro h; rw [← h,zero_mul] at hl; exact (not_lt.mpr hd) hl)
  have hx := lt_of_mul_lt_mul_left (ht.trans_lt hl) hm
  have hy : t^2 < 11/200*S := by
    have ha := pow_lt_pow_left₀ hx (abs_nonneg _) (show 2≠0 by decide)
    rw [sq_abs] at ha
    exact ha.trans_le hb
  have hs' : 0 < S := by linarith only [sq_nonneg t,hy]
  have hz : 0 < Z := lt_of_lt_of_le (by positivity) h2
  have ha : Z+M*t^2 ≤ 100/81*Z := by
    linarith only [mul_lt_mul_of_pos_left hy hm',h2,mul_nonneg hs hm]
  have hc : V*(Z+M*t^2) ≤ S*Z^2 :=
    (mul_le_mul h4 ha (by positivity) (by positivity)).trans_eq (by ring)
  have he : Z^2 ≤ S*D^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hz)
    linarith only [hh,mul_le_mul_of_nonneg_right hc (sq_nonneg D)]
  have hj := pow_le_pow_left₀ (by positivity) h2 2
  have hk := pow_le_pow_left₀ hd hl.le 2
  linarith only [he,hj,mul_le_mul_of_nonneg_left hk hs,
    mul_le_mul_of_nonneg_left hb (mul_nonneg hs (sq_nonneg M)),sq_pos_of_pos (mul_pos hs' hm')]

end Kasumi.Grid.Deep.Spread
#print axioms Kasumi.Grid.Deep.Spread.interpolate
#print axioms Kasumi.Grid.Deep.Spread.estimate
