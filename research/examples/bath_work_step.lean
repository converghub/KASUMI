import bath_cycle

/-! Enclosures for the incremental mode on one time cell. Temperature
bounds hold on the closed cell, even when the front arrives inside it. -/
noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory

variable {q T : ℝ → ℝ} {s t h l r : ℝ}

theorem speed_slice (hc : ContinuousOn T slab)
    (hv : ∀ x ∈ slab, q x = (∫ z in (0:ℝ)..x, T z)/8)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hb : ∀ z ∈ Icc s t, T z ∈ Icc l r) :
    q t ∈ Icc (q s + (t-s)*l/8) (q s + (t-s)*r/8) := by
  have hi := (hc.mono (Icc_subset_Icc hs ht)).intervalIntegrable_of_Icc (μ := volume) hst
  have he := intervalIntegral.integral_add_adjacent_intervals
    ((hc.mono (Icc_subset_Icc le_rfl (hst.trans ht))).intervalIntegrable_of_Icc hs) hi
  have hlo := intervalIntegral.integral_mono_on hst (intervalIntegrable_const (c := l))
    hi (fun z hz => (hb z hz).1)
  have hhi := intervalIntegral.integral_mono_on hst hi (intervalIntegrable_const (c := r))
    (fun z hz => (hb z hz).2)
  simp only [intervalIntegral.integral_const,smul_eq_mul] at hlo hhi
  rw [hv s ⟨hs,hst.trans ht⟩,hv t ⟨hs.trans hst,ht⟩,← he]
  constructor <;> linarith only [hlo,hhi]

theorem affine_shift (s h a b : ℝ) :
    (∫ z in s..(s+h), a + (z-s)*b/8) = h*a+h^2*b/16 := by
  have hc : Continuous (fun z : ℝ => a + (z-s)*b/8) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z : ℝ => (z-s)*a+(z-s)^2*b/16) _ (hc.intervalIntegrable _ _)]
  · ring
  · intro z _
    have hd := (hasDerivAt_id' z).sub_const s
    apply ((hd.mul_const a).add (((hd.pow 2).mul_const b).div_const 16)).congr_deriv
    norm_num
    ring

/-- Both endpoints of the temperature box drive the velocity and its
integral. The second update retains the exact factor of one half. -/
theorem piston_step (hq : Continuous q) (hc : ContinuousOn T slab)
    (hv : ∀ x ∈ slab, q x = (∫ z in (0:ℝ)..x, T z)/8)
    (hs : 0 ≤ s) (hh : 0 ≤ h) (ht : s+h ≤ 1)
    (hb : ∀ z ∈ Icc s (s+h), T z ∈ Icc l r) :
    q (s+h) ∈ Icc (q s+h*l/8) (q s+h*r/8) ∧
    (∫ z in (0:ℝ)..(s+h), q z) - (∫ z in (0:ℝ)..s, q z) ∈
      Icc (h*q s+h^2*l/16) (h*q s+h^2*r/16) := by
  have hst : s ≤ s+h := le_add_of_nonneg_right hh
  refine ⟨by simpa only [add_sub_cancel_left] using speed_slice hc hv hs hst ht hb,?_⟩
  have hz (z : ℝ) (hZ : z ∈ Icc s (s+h)) :
      q z ∈ Icc (q s + (z-s)*l/8) (q s + (z-s)*r/8) :=
    speed_slice hc hv hs hZ.1 (hZ.2.trans ht)
      (fun x hx => hb x ⟨hx.1,hx.2.trans hZ.2⟩)
  have hi (a : ℝ) : IntervalIntegrable (fun z => q s + (z-s)*a/8) volume s (s+h) :=
    (show Continuous (fun z : ℝ => q s + (z-s)*a/8) by fun_prop).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hq.intervalIntegrable 0 s) (hq.intervalIntegrable s (s+h)),add_sub_cancel_left,
    ← affine_shift s h (q s) l,← affine_shift s h (q s) r]
  exact ⟨intervalIntegral.integral_mono_on hst (hi l) (hq.intervalIntegrable _ _)
    (fun z hZ => (hz z hZ).1),intervalIntegral.integral_mono_on hst (hq.intervalIntegrable _ _)
      (hi r) (fun z hZ => (hz z hZ).2)⟩

/-- Independent pressure-work quadrature, using endpoint speeds to
bound the product on the full cell. -/
theorem piston_work_step (hq : Continuous q) (hc : ContinuousOn T slab)
    (hv : ∀ x ∈ slab, q x = (∫ z in (0:ℝ)..x, T z)/8)
    (hs : 0 ≤ s) (hh : 0 ≤ h) (ht : s+h ≤ 1)
    (hb : ∀ z ∈ Icc s (s+h), T z ∈ Icc l r) (hl : 0 ≤ l) (hp : 0 ≤ q s) :
    (∫ z in s..(s+h), 2*(T z/16)*q z) ∈ Icc (h*2*(l/16)*q s) (h*2*(r/16)*q (s+h)) := by
  have hst : s ≤ s+h := le_add_of_nonneg_right hh
  have hi : IntervalIntegrable (fun z => 2*(T z/16)*q z) volume s (s+h) :=
    ((continuousOn_const.mul ((hc.mono (Icc_subset_Icc hs ht)).div_const 16)).mul
      hq.continuousOn).intervalIntegrable_of_Icc hst
  have bounds (z : ℝ) (hz : z ∈ Icc s (s+h)) :
      2*(T z/16)*q z ∈ Icc (2*(l/16)*q s) (2*(r/16)*q (s+h)) := by
    have h₁ := (speed_slice hc hv hs hz.1 (hz.2.trans ht)
      (l := l) (r := r) (fun x hx => hb x ⟨hx.1,hx.2.trans hz.2⟩)).1
    have h₂ := (speed_slice hc hv (hs.trans hz.1) hz.2 ht
      (l := l) (r := r) (fun x hx => hb x ⟨hz.1.trans hx.1,hx.2⟩)).1
    have h₃ : q s ≤ q z := le_trans (le_add_of_nonneg_right
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hz.1) hl) (by norm_num))) h₁
    have h₄ : q z ≤ q (s+h) := le_trans (le_add_of_nonneg_right
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hz.2) hl) (by norm_num))) h₂
    have hlo : 2*(l/16) ≤ 2*(T z/16) := by linarith only [(hb z hz).1]
    have hhi : 2*(T z/16) ≤ 2*(r/16) := by linarith only [(hb z hz).2]
    have hn : 0 ≤ 2*(T z/16) := le_trans (by positivity) hlo
    exact ⟨mul_le_mul hlo h₃ hp hn,mul_le_mul hhi h₄ (hp.trans h₃) (hn.trans hhi)⟩
  have hlo := intervalIntegral.integral_mono_on hst (intervalIntegrable_const (c := 2*(l/16)*q s))
    hi (fun z hz => (bounds z hz).1)
  have hhi := intervalIntegral.integral_mono_on hst hi
    (intervalIntegrable_const (c := 2*(r/16)*q (s+h))) (fun z hz => (bounds z hz).2)
  simp only [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left] at hlo hhi
  constructor <;> linarith only [hlo,hhi]

end Kasumi.Bath
end
#print axioms Kasumi.Bath.speed_slice
#print axioms Kasumi.Bath.affine_shift
#print axioms Kasumi.Bath.piston_step
#print axioms Kasumi.Bath.piston_work_step
