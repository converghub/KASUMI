import CoinBase
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-! A finite proof of Hoeffding's moment generating function estimate.
The bias under an exponential tilt of size t moves by at most t for t ≥ 0.
A partition into n steps of length t/n then costs at most t²/(2n)
in excess of the exact exponent. -/
noncomputable section
namespace Kasumi.Coin
open Real

private def moment (z t : ℝ) : ℝ :=
  (1+z)/2 * exp t + (1-z)/2 * exp (-t)

private def drift (z t : ℝ) : ℝ :=
  (1+z)/2 * exp t - (1-z)/2 * exp (-t)

private theorem moment_pos {z : ℝ} (hz : |z| ≤ 1) (t : ℝ) :
    0 < moment z t := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hz
  have hp : 0 ≤ (1+z)/2 := by linarith
  have hq : 0 ≤ (1-z)/2 := by linarith
  unfold moment
  rcases lt_or_eq_of_le hp with h|h
  · exact add_pos_of_pos_of_nonneg (mul_pos h (exp_pos _)) (mul_nonneg hq (exp_pos _).le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hp (exp_pos _).le)
      (mul_pos (by linarith only [h]) (exp_pos _))

private theorem exp_pair {s : ℝ} (hs : 0 ≤ s) :
    (1-s) * exp s ≤ (1+s) * exp (-s) := by
  have h₁ : 0 ≤ 1+s := by linarith
  rcases le_total 1 s with h|h
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_pos _).le)
      (mul_nonneg h₁ (exp_pos _).le)
  · have ha := (abs_le.mp (exp_bound (by rwa [abs_of_nonneg hs] : |s| ≤ 1)
      (n := 3) (by decide))).2
    have hb := (abs_le.mp (exp_bound (by rwa [abs_neg,abs_of_nonneg hs] : |-s| ≤ 1)
      (n := 3) (by decide))).1
    rw [abs_of_nonneg hs] at ha
    rw [abs_neg,abs_of_nonneg hs] at hb
    norm_num [Finset.sum_range_succ,Nat.factorial] at ha hb
    linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left hb h₁,pow_nonneg hs 3]

private theorem exp_ratio {t : ℝ} (ht : 0 ≤ t) :
    2*(exp t - 1) ≤ t*(exp t + 1) := by
  have h := mul_le_mul_of_nonneg_right (exp_pair (show 0 ≤ t/2 by positivity)) (exp_pos (t/2)).le
  rw [mul_assoc,mul_assoc,← exp_add,← exp_add,neg_add_cancel,exp_zero,add_halves] at h
  linarith only [h]

private theorem drift_le {z t : ℝ} (hz : |z| ≤ 1) (ht : 0 ≤ t) :
    drift z t ≤ (z+t) * moment z t := by
  have he := exp_pos t
  have h := mul_le_mul_of_nonneg_right (exp_ratio ht)
    (show 0 ≤ 2*exp t*moment z t by have := moment_pos hz t; positivity)
  have hs := mul_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr ht))
    (sq_nonneg ((1+z)*exp t - (1-z)))
  have hi : ((z+t)*moment z t - drift z t) * (2*exp t*(exp t+1)) =
      (t*(exp t+1) - 2*(exp t-1)) * (2*exp t*moment z t) +
        (exp t-1)*((1+z)*exp t - (1-z))^2 := by
    rw [moment,drift,exp_neg]
    field_simp
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (show 0 < 2*exp t*(exp t+1) by positivity)
  rw [hi]
  linarith only [h,hs]

private theorem step {z t h : ℝ} (hz : |z| ≤ 1) (ht : 0 ≤ t)
    (hl : 0 ≤ h) (hu : h ≤ 1) :
    moment z (t+h) ≤ moment z t * exp (h*(z+t)+h^2) := by
  have h₁ := (abs_le.mp (abs_exp_sub_one_sub_id_le
    (show |h| ≤ 1 by rwa [abs_of_nonneg hl]))).2
  have h₂ := (abs_le.mp (abs_exp_sub_one_sub_id_le
    (show |-h| ≤ 1 by rwa [abs_neg,abs_of_nonneg hl]))).2
  obtain ⟨ha,hb⟩ := abs_le.mp hz
  have hp : 0 ≤ (1+z)/2 * exp t := mul_nonneg (by linarith only [ha]) (exp_pos _).le
  have hq : 0 ≤ (1-z)/2 * exp (-t) := mul_nonneg (by linarith only [hb]) (exp_pos _).le
  calc
    _ ≤ moment z t * (1+h^2) + h*drift z t := by
      rw [moment,moment,drift,exp_add,neg_add,exp_add]
      linarith only [mul_le_mul_of_nonneg_left h₁ hp,mul_le_mul_of_nonneg_left h₂ hq]
    _ ≤ moment z t * (h*(z+t)+h^2+1) := by
      linarith only [mul_le_mul_of_nonneg_left (drift_le hz ht) hl]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (moment_pos hz t).le

private theorem iterate {z h : ℝ} (hz : |z| ≤ 1) (hl : 0 ≤ h) (hu : h ≤ 1) (n : ℕ) :
    moment z (n*h) ≤ exp (z*(n*h)+(n*h)^2/2+n*h^2/2) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,mul_zero,neg_zero,exp_zero,moment,mul_one]
    norm_num
    linarith
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    refine (step hz (by positivity) hl hu).trans
      ((mul_le_mul_of_nonneg_right ih (exp_pos _).le).trans ?_)
    rw [← exp_add]
    exact le_of_eq (congrArg exp (by ring))

private theorem moment_nonnegative_bound {z t : ℝ} (hz : |z| ≤ 1) (ht : 0 ≤ t) :
    moment z t ≤ exp (z*t+t^2/2) := by
  rw [← log_le_iff_le_exp (moment_pos hz _)]
  by_contra! h
  let d := log (moment z t) - (z*t+t^2/2)
  have hd : 0 < d := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt (max t (t^2/(2*d)))
  obtain ⟨htn,hnd⟩ := max_lt_iff.mp hn
  have hn0 : 0 < (n:ℝ) := ht.trans_lt htn
  have hstep := iterate hz (show 0 ≤ t/n by positivity)
    ((div_le_one hn0).mpr htn.le) n
  rw [mul_div_cancel₀ _ hn0.ne', ← log_le_iff_le_exp (moment_pos hz _)] at hstep
  have hsmall : (n:ℝ)*(t/n)^2/2 < d := by
    rw [show (n:ℝ)*(t/n)^2/2 = t^2/(2*n) by field_simp; ring]
    rw [div_lt_iff₀ (by positivity : 0 < 2*(n:ℝ))]
    rw [div_lt_iff₀ (by positivity : 0 < 2*d)] at hnd
    linarith only [hnd]
  unfold d at hsmall
  linarith only [hstep,hsmall]

private theorem moment_bound {z : ℝ} (hz : |z| ≤ 1) (t : ℝ) :
    moment z t ≤ exp (z*t+t^2/2) := by
  rcases le_total 0 t with h|h
  · exact moment_nonnegative_bound hz h
  · have hx := moment_nonnegative_bound (z := -z) (by rwa [abs_neg]) (neg_nonneg.mpr h)
    rw [neg_mul_neg,neg_sq] at hx
    refine le_trans (le_of_eq ?_) hx
    rw [moment,moment,neg_neg]
    ring

theorem bit_mgf {z : ℝ} (hz : |z| ≤ 1) (t : ℝ) :
    (∑ b : Bool, (1 + z*bit b)/2 * exp (t*(bit b-z))) ≤ exp (t^2/2) := by
  calc
    _ = moment z t * exp (-(z*t)) := by
      rw [Fintype.sum_bool,moment]
      simp only [bit,if_true,Bool.false_eq_true,if_false]
      rw [add_mul,mul_assoc,mul_assoc,← exp_add,← exp_add]
      congr 3 <;> ring
    _ ≤ exp (z*t+t^2/2) * exp (-(z*t)) :=
      mul_le_mul_of_nonneg_right (moment_bound hz t) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem mgf {I : Type} [Fintype I] [DecidableEq I] {z : ℝ}
    (hz : |z| ≤ 1) (t : ℝ) (w : I → ℝ) :
    mean z (fun x => exp (t * ∑ i, w i * (bit (x i) - z))) ≤
      exp ((t^2/2) * ∑ i, (w i)^2) := by
  simp_rw [Finset.mul_sum,exp_sum, ← mul_assoc]
  rw [mean_prod z (fun i b => exp (t * w i * (bit b - z)))]
  refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (weight_nonneg hz b) (exp_pos _).le) (fun i _ => ?_)
  exact (bit_mgf hz (t*w i)).trans_eq (congrArg exp (by ring))

end Kasumi.Coin

#print axioms Kasumi.Coin.bit_mgf
#print axioms Kasumi.Coin.mgf
