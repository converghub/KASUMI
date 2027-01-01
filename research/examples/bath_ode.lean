import bath_heat
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A causal integrating factor for the water packet. Increasing the
relaxation rate strictly reduces the time integral of the unit response. -/
noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory

def twiceClock (k : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t, 2*k s
def decayInt (k f : ℝ → ℝ) (t : ℝ) :=
  Real.exp (-twiceClock k t) * ∫ s in (0:ℝ)..t, Real.exp (twiceClock k s) * f s
def lag (k : ℝ → ℝ) := decayInt k (fun _ => 1)
def memoryB (k : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t, lag k s

theorem decayInt_zero (k f : ℝ → ℝ) : decayInt k f 0 = 0 := by
  simp [decayInt]

variable {k l f : ℝ → ℝ}

theorem integral_rate (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun u => ∫ s in (0:ℝ)..u, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem twiceClock_deriv (hk : Continuous k) (t : ℝ) :
    HasDerivAt (twiceClock k) (2*k t) t :=
  integral_rate (continuous_const.mul hk) t

theorem decayInt_deriv (hk : Continuous k) (hf : Continuous f) (t : ℝ) :
    HasDerivAt (decayInt k f) (f t - 2*k t*decayInt k f t) t := by
  have hc : Continuous (twiceClock k) := continuous_iff_continuousAt.mpr
    (fun s => (twiceClock_deriv hk s).continuousAt)
  apply ((twiceClock_deriv hk t).neg.exp.mul (integral_rate (hc.rexp.mul hf) t)).congr_deriv
  have he : Real.exp (-twiceClock k t) * Real.exp (twiceClock k t) = 1 := by
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  unfold decayInt
  rw [← mul_assoc (Real.exp (-twiceClock k t)) (Real.exp (twiceClock k t)), he]
  ring

theorem lag_deriv (hk : Continuous k) (t : ℝ) :
    HasDerivAt (lag k) (1 - 2*k t*lag k t) t :=
  decayInt_deriv hk continuous_const t

theorem lag_cont (hk : Continuous k) : Continuous (lag k) :=
  continuous_iff_continuousAt.mpr (fun t => (lag_deriv hk t).continuousAt)

theorem memoryB_deriv (hk : Continuous k) (t : ℝ) :
    HasDerivAt (memoryB k) (lag k t) t :=
  integral_rate (lag_cont hk) t

theorem time_kernel (k : ℝ → ℝ) (t : ℝ) :
    lag k t = ∫ s in (0:ℝ)..t, Real.exp (twiceClock k s - twiceClock k t) := by
  unfold lag decayInt
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [mul_one,← Real.exp_add,neg_add_eq_sub]

theorem clock_order (hk : Continuous k) (hl : Continuous l) {s t : ℝ}
    (hs : 0 ≤ s) (ht : s < t) (h : ∀ x ∈ Ioc (0:ℝ) t, l x < k x) :
    twiceClock k s - twiceClock k t < twiceClock l s - twiceClock l t := by
  have sub (f : ℝ → ℝ) (hf : Continuous f) :
      twiceClock f t = twiceClock f s + ∫ x in s..t, 2*f x :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_const.mul hf).intervalIntegrable 0 s)
      ((continuous_const.mul hf).intervalIntegrable s t)).symm
  rw [sub k hk,sub l hl]
  have hi : (∫ x in s..t, 2*l x) < ∫ x in s..t, 2*k x :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ht
      (continuous_const.mul hl).continuousOn (continuous_const.mul hk).continuousOn
      (fun x hx => mul_le_mul_of_nonneg_left (h x ⟨hs.trans_lt hx.1,hx.2⟩).le (by norm_num))
      ⟨t,⟨ht.le,le_rfl⟩,mul_lt_mul_of_pos_left (h _ ⟨hs.trans_lt ht,le_rfl⟩) (by norm_num)⟩
  linarith only [hi]

theorem lag_lt (hk : Continuous k) (hl : Continuous l) {t : ℝ}
    (ht : 0 < t) (h : ∀ s ∈ Ioc (0:ℝ) t, l s < k s) : lag k t < lag l t := by
  have hc (f : ℝ → ℝ) (hf : Continuous f) :
      Continuous (fun s => Real.exp (twiceClock f s - twiceClock f t)) := by
    have hd : Continuous (twiceClock f) := continuous_iff_continuousAt.mpr
      (fun s => (twiceClock_deriv hf s).continuousAt)
    exact (hd.sub continuous_const).rexp
  rw [time_kernel,time_kernel]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ht
    (hc k hk).continuousOn (hc l hl).continuousOn ?_
    ⟨0,⟨le_rfl,ht.le⟩,Real.exp_lt_exp.mpr (clock_order hk hl le_rfl ht h)⟩
  intro s hs
  rcases hs.2.eq_or_lt with he|he
  · simp only [he,sub_self,le_refl]
  · exact (Real.exp_lt_exp.mpr (clock_order hk hl hs.1.le he h)).le

theorem memory_lt (hk : Continuous k) (hl : Continuous l) {t : ℝ}
    (ht : 0 < t) (h : ∀ s ∈ Ioc (0:ℝ) t, l s < k s) : memoryB k t < memoryB l t :=
  intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ht
    (lag_cont hk).continuousOn (lag_cont hl).continuousOn
    (fun _ hs => (lag_lt hk hl hs.1 (fun x hx => h x ⟨hx.1,hx.2.trans hs.2⟩)).le)
    ⟨t,⟨ht.le,le_rfl⟩,lag_lt hk hl ht h⟩

theorem lag_bounds (hk : Continuous k) {t : ℝ} (ht : 0 ≤ t)
    (hs : ∀ s ∈ Icc 0 t, 0 ≤ k s) : lag k t ∈ Icc (0:ℝ) t := by
  have hd : Continuous (twiceClock k) := continuous_iff_continuousAt.mpr
    (fun s => (twiceClock_deriv hk s).continuousAt)
  have hc : Continuous (fun s => Real.exp (twiceClock k s - twiceClock k t)) :=
    (hd.sub continuous_const).rexp
  rw [time_kernel]
  refine ⟨intervalIntegral.integral_nonneg ht (fun _ _ => (Real.exp_pos _).le),?_⟩
  have he (x : ℝ) (hx : x ∈ Icc 0 t) :
      Real.exp (twiceClock k x - twiceClock k t) ≤ 1 := by
    have hi : 0 ≤ ∫ s in x..t, 2*k s :=
      intervalIntegral.integral_nonneg hx.2 (fun s h =>
        mul_nonneg (by norm_num) (hs s ⟨hx.1.trans h.1,h.2⟩))
    have ha : twiceClock k x + (∫ s in x..t, 2*k s) = twiceClock k t :=
      intervalIntegral.integral_add_adjacent_intervals
        ((continuous_const.mul hk).intervalIntegrable 0 x)
        ((continuous_const.mul hk).intervalIntegrable x t)
    exact Real.exp_le_one_iff.mpr (by linarith only [hi,ha])
  simpa only [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one] using
    intervalIntegral.integral_mono_on ht (hc.intervalIntegrable 0 t (μ := volume))
      (intervalIntegrable_const (c := (1:ℝ))) he

end Kasumi.Bath
end
#print axioms Kasumi.Bath.decayInt_zero
#print axioms Kasumi.Bath.integral_rate
#print axioms Kasumi.Bath.twiceClock_deriv
#print axioms Kasumi.Bath.decayInt_deriv
#print axioms Kasumi.Bath.lag_deriv
#print axioms Kasumi.Bath.lag_cont
#print axioms Kasumi.Bath.memoryB_deriv
#print axioms Kasumi.Bath.time_kernel
#print axioms Kasumi.Bath.clock_order
#print axioms Kasumi.Bath.lag_lt
#print axioms Kasumi.Bath.memory_lt
#print axioms Kasumi.Bath.lag_bounds
