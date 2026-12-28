import SlipClock
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! For positive solutions the ratio d/w − 1 is nondecreasing. The clock
d + √(d/w − 1) is constant after separation. This gives one departure
parameter for the whole time interval, including a possible waiting time. -/
noncomputable section
namespace Kasumi.SlipClock
open Set

structure Solution (w : ℝ → ℝ) (T : ℝ) : Prop where
  initial : w 0 = 1
  positive : ∀ s ∈ Icc 0 T, 0 < w s
  rate : ∀ s ∈ Icc 0 T, HasDerivAt w (-(gain (d s) (w s)) * w s) s

def ratio (w : ℝ → ℝ) (s : ℝ) := d s / w s - 1
def clock (w : ℝ → ℝ) (s : ℝ) := d s + Real.sqrt (ratio w s)

variable {w : ℝ → ℝ} {T s t : ℝ}

theorem slip_solution {c : ℝ} (hc : c ≤ 1) (T : ℝ) : Solution (slip c) T :=
  ⟨slip_zero c hc, fun s _ => slip_pos c s, fun s _ => slip_rate c s⟩

/-- The sign condition follows from the equation on the same closed interval.
The integrating factor for the square only needs an upper bound on the gain. -/
theorem solution_of_rate (h₀ : w 0 = 1)
    (hr : ∀ s ∈ Icc 0 T, HasDerivAt w (-(gain (d s) (w s)) * w s) s) :
    Solution w T := by
  refine ⟨h₀, ?_, hr⟩
  intro t ht
  have hw : ContinuousOn w (Icc 0 T) := fun s hs => (hr s hs).continuousAt.continuousWithinAt
  have hd : Continuous d := continuous_iff_continuousAt.mpr fun s => (d_rate s).continuousAt
  have hg : ContinuousOn (fun s => gain (d s) (w s)) (Icc 0 T) := by
    unfold gain
    fun_prop
  obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (ht.1.trans ht.2)) hg
  let C := gain (d u) (w u)
  have hsq (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivAt (fun v => (w v)^2 * Real.exp (2*C*v))
        (2 * (C - gain (d s) (w s)) * (w s)^2 * Real.exp (2*C*s)) s := by
    convert ((hr s hs).pow 2).mul ((hasDerivAt_id' s).const_mul (2*C)).exp using 1
    norm_num
    ring
  by_contra! hn
  have hw' := hw.mono (Icc_subset_Icc_right ht.2)
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' ht.1 hw'
    (show (0:ℝ) ∈ Icc (w t) (w 0) from ⟨hn, h₀.symm ▸ zero_le_one⟩)
  have hle := PhaseODE.ordered hs.1
    (fun v hv => hsq v ⟨hv.1, hv.2.trans (hs.2.trans ht.2)⟩)
    (fun v hv => by
      have hp : 0 ≤ C - gain (d v) (w v) :=
        sub_nonneg.mpr (hu ⟨hv.1, hv.2.trans (hs.2.trans ht.2)⟩)
      positivity)
  norm_num [h₀, he] at hle

theorem ratio_rate (h : Solution w T) (hs : s ∈ Icc 0 T) :
    HasDerivAt (ratio w) (2 * d s * Real.sqrt |ratio w s|) s := by
  have hp := h.positive s hs
  have he : w s * (d s - w s) = (w s)^2 * ratio w s := by
    unfold ratio
    field_simp
    ring
  convert ((d_rate s).div (h.rate s hs) hp.ne').sub_const 1 using 1
  rw [gain, he, abs_mul, abs_of_nonneg (sq_nonneg (w s)), Real.sqrt_mul (sq_nonneg (w s)),
    Real.sqrt_sq hp.le]
  field_simp
  ring

theorem ratio_mono (h : Solution w T) : MonotoneOn (ratio w) (Icc 0 T) := by
  intro s hs t ht hst
  exact PhaseODE.ordered hst
    (fun u hu => ratio_rate h ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩)
    (fun u _ => mul_nonneg (mul_nonneg (by norm_num) (d_pos u).le) (Real.sqrt_nonneg _))

theorem ratio_ge (h : Solution w T) (hs : s ∈ Icc 0 T) : 0 ≤ ratio w s := by
  have hz : ratio w 0 = 0 := by simp [ratio, d_zero, h.initial]
  exact hz ▸ ratio_mono h (left_mem_Icc.mpr (hs.1.trans hs.2)) hs hs.1

theorem clock_const (h : Solution w T) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hst : s ≤ t) (hr : 0 < ratio w s) : clock w t = clock w s := by
  apply PhaseODE.constant_ends hst
  intro u hu
  have huT : u ∈ Icc 0 T := ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
  have hp := hr.trans_le (ratio_mono h hs huT hu.1)
  have hp' := Real.sqrt_pos_of_pos hp
  convert (d_rate u).add ((ratio_rate h huT).sqrt hp.ne') using 1
  rw [abs_of_pos hp]
  field_simp
  ring

theorem clock_anti (h : Solution w T) : AntitoneOn (clock w) (Icc 0 T) := by
  intro s hs t ht hst
  by_contra! hlt
  obtain ⟨m, hsm, hmt⟩ := exists_between hlt
  have hc : ContinuousOn (clock w) (Icc s t) := by
    intro u hu
    have huT : u ∈ Icc 0 T := ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
    exact ((d_rate u).continuousAt.add (ratio_rate h huT).continuousAt.sqrt).continuousWithinAt
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hst hc (show m ∈ Icc _ _ from ⟨hsm.le,hmt.le⟩)
  have huT : u ∈ Icc 0 T := ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
  have hdu : d u ≤ d s := Real.exp_le_exp.mpr (neg_le_neg hu.1)
  have hpos : 0 < ratio w u := by
    apply (ratio_ge h huT).lt_of_ne
    intro hz
    simp only [clock, ← hz, Real.sqrt_zero, add_zero] at he
    exact (not_le.mpr hsm) (he.symm.le.trans (hdu.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))))
  exact hmt.ne (he.symm.trans (clock_const h huT ht hu.2 hpos).symm)

theorem classification (h : Solution w T) (hT : 0 ≤ T) :
    ∃ c ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc 0 T, w s = slip c s := by
  have h₀ := left_mem_Icc.mpr hT
  have h₁ := right_mem_Icc.mpr hT
  have hz : clock w 0 = 1 := by simp [clock, ratio, h.initial, d_zero]
  refine ⟨clock w T, ⟨add_nonneg (d_pos T).le (Real.sqrt_nonneg _),
    (clock_anti h h₀ h₁ hT).trans_eq hz⟩, ?_⟩
  intro s hs
  have hr : (max (clock w T - d s) 0)^2 = ratio w s := by
    rcases (ratio_ge h hs).eq_or_lt with he|hp
    · have hle := clock_anti h hs h₁ hs.2
      rw [show clock w s = d s by simp [clock, ← he]] at hle
      rw [max_eq_right (sub_nonpos.mpr hle), ← he, zero_pow (by decide : 2 ≠ 0)]
    rw [clock_const h hs h₁ hs.2 hp, clock, add_sub_cancel_left,
      max_eq_left (Real.sqrt_nonneg _), Real.sq_sqrt hp.le]
  rw [slip, hr, ratio, add_sub_cancel, div_div_eq_mul_div, mul_div_cancel_left₀ _ (d_pos s).ne']

theorem bounds (h : Solution w T) (hs : s ∈ Icc 0 T) :
    slip 1 s ≤ w s ∧ w s ≤ slip 0 s := by
  obtain ⟨c,hc,he⟩ := classification h (hs.1.trans hs.2)
  rw [he s hs, delayed 0 s (d_pos s).le]
  refine ⟨?_, slip_le c s⟩
  unfold slip
  exact div_le_div_of_nonneg_left (d_pos s).le (by positivity)
    (add_le_add_left (pow_le_pow_left₀ (le_max_right _ _)
      (max_le_max_right _ (sub_le_sub_right hc.2 _)) 2) _)

end Kasumi.SlipClock
#print axioms Kasumi.SlipClock.slip_solution
#print axioms Kasumi.SlipClock.solution_of_rate
#print axioms Kasumi.SlipClock.ratio_rate
#print axioms Kasumi.SlipClock.ratio_mono
#print axioms Kasumi.SlipClock.ratio_ge
#print axioms Kasumi.SlipClock.clock_const
#print axioms Kasumi.SlipClock.clock_anti
#print axioms Kasumi.SlipClock.classification
#print axioms Kasumi.SlipClock.bounds
