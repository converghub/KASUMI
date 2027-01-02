import medium_ann_ledger

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Material Set Driven

/-! A rational centre for the radius ratio. Take the difference of
two logarithms with small arguments to bound the series remainder. -/
set_option maxHeartbeats 4000000 in
theorem log_centre :
    Real.log (126267671219/73732328781) ∈
      Icc (53796267163/10^11) (53796267167/10^11) := by
  have hp := Real.abs_log_sub_add_sum_range_le
    (show |(26267671219/10^11 : ℝ)| < 1 by rw [abs_of_pos (by norm_num)]; norm_num) 19
  have hm := Real.abs_log_sub_add_sum_range_le
    (show |(-(26267671219/10^11) : ℝ)| < 1 by rw [abs_neg,abs_of_pos (by norm_num)]; norm_num) 19
  rw [abs_le,abs_of_pos (by norm_num : (0:ℝ) < 26267671219/10^11)] at hp
  rw [abs_le,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 26267671219/10^11)] at hm
  rw [show (126267671219/73732328781 : ℝ) =
    (1 - -(26267671219/10^11))/(1-26267671219/10^11) by norm_num,
    Real.log_div (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ] at hp hm ⊢
  constructor <;> linarith

def InnerBand (w : ℝ) := w ∈ Icc (129352357253/10^12) (129352357290/10^12)

theorem log_ratio_bound {l q : ℝ} (hq : 0 < q) (hl : 0 < l)
    (hs : l^2 = q^2+1/4) (h : InnerBand (q^2)) :
    Real.log l - Real.log q ∈ Icc (53796267157/10^11) (53796267172/10^11) := by
  let z : ℝ := 126267671219/73732328781
  have hz : 0 < z := by unfold z; norm_num
  have hc : Real.log z ∈ Icc (53796267163/10^11) (53796267167/10^11) := log_centre
  have ha := Real.log_le_sub_one_of_pos (show 0 < l^2/(q^2*z^2) by positivity)
  have hb := Real.log_le_sub_one_of_pos (show 0 < q^2*z^2/l^2 by positivity)
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at ha hb
  simp only [Nat.cast_ofNat] at ha hb
  have hu : l^2/(q^2*z^2)-1 ≤ 1/10^10 := by
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    unfold z
    linarith [h.1]
  have hd : q^2*z^2/l^2-1 ≤ 11/10^11 := by
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    unfold z
    linarith [h.2]
  constructor <;> linarith [hc.1,hc.2]

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.log_centre
#print axioms Kasumi.FreeBoundary.Medium.Annulus.log_ratio_bound
