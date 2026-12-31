import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! All forward branches of the continuous square root law, including
the possibility of a dormant interval. No division at a zero. -/
noncomputable section
namespace Kasumi.Evolve
open Set Filter Topology

def start (s : ℝ) := (max s 0)^2

theorem start_rate (s : ℝ) : HasDerivAt start (2 * max s 0) s := by
  rcases lt_trichotomy s 0 with h|h|h
  · rw [max_eq_right h.le, mul_zero]
    apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht
    simp [start, max_eq_right (le_of_lt ht)]
  · subst s
    simp only [max_self, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have ht : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
    have lim : Tendsto (fun t : ℝ => max t 0) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using ht.tendsto 0)
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t ≠ 0 at ht
    rcases lt_or_gt_of_ne ht with hn|hp
    · simp [start, max_eq_right hn.le]
    · simp [start, max_eq_left hp.le, pow_two, ← mul_assoc, ht]
  · rw [max_eq_left h.le]
    have d : HasDerivAt (fun t : ℝ => t^2) (2*s) s := by
      simpa using (hasDerivAt_id' s).pow 2
    apply d.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with t ht
    simp [start, max_eq_left (le_of_lt ht)]

theorem start_smooth : ContDiff ℝ 1 start := by
  refine contDiff_one_iff_deriv.mpr ⟨fun s => (start_rate s).differentiableAt, ?_⟩
  rw [show deriv start = fun s => 2 * max s 0 from funext fun s => (start_rate s).deriv]
  exact continuous_const.mul (continuous_id.max continuous_const)

variable {b T : ℝ} {w : ℝ → ℝ}

def History (b T : ℝ) (w : ℝ → ℝ) :=
  ∀ t ∈ Icc 0 T, HasDerivAt w (2 * Real.sqrt (b * w t)) t

theorem increasing (h : History b T w) : MonotoneOn w (Icc 0 T) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h t (interior_subset ht)).hasDerivWithinAt)
    (fun _ _ => mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

/-- The square root is affine between any two times with no zero in
the open interval. The left endpoint itself may be a zero. -/
theorem active (hb : 0 ≤ b) (h : History b T w) {a t : ℝ} (ha : 0 ≤ a)
    (hat : a ≤ t) (ht : t ≤ T) (hp : ∀ s ∈ Ioo a t, 0 < w s) :
    Real.sqrt (w t) = Real.sqrt (w a) + Real.sqrt b * (t - a) := by
  let g := fun s => Real.sqrt (w s) - Real.sqrt b * s
  have hc : ContinuousOn g (Icc a t) :=
    (fun s hs => (h s ⟨ha.trans hs.1,hs.2.trans ht⟩).continuousAt.sqrt.continuousWithinAt.sub
      (continuous_const.mul continuous_id).continuousWithinAt)
  have hd (s : ℝ) (hs : s ∈ interior (Icc a t)) :
      HasDerivWithinAt g 0 (interior (Icc a t)) s := by
    rw [interior_Icc] at hs
    have p := hp s hs
    have d := ((h s ⟨ha.trans hs.1.le,hs.2.le.trans ht⟩).sqrt p.ne').sub
      ((hasDerivAt_id' s).const_mul (Real.sqrt b))
    rw [Real.sqrt_mul hb] at d
    have hne := (Real.sqrt_pos.2 p).ne'
    convert d.hasDerivWithinAt using 1
    field_simp
    ring
  have l := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc hd (fun _ _ => le_rfl)
  have r := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc hd (fun _ _ => le_rfl)
  have e := (l (left_mem_Icc.mpr hat) (right_mem_Icc.mpr hat) hat).antisymm
    (r (left_mem_Icc.mpr hat) (right_mem_Icc.mpr hat) hat)
  unfold g at e
  linarith only [e]

theorem last_zero (hT : 0 ≤ T) (h : History b T w) (hz : w 0 = 0) :
    ∃ a ∈ Icc 0 T, (∀ s ∈ Icc 0 a, w s = 0) ∧ (∀ s ∈ Ioc a T, 0 < w s) := by
  have hc : ContinuousOn w (Icc 0 T) := fun s hs => (h s hs).continuousAt.continuousWithinAt
  have cp := isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_singleton (x := (0:ℝ)))) inter_subset_left
  obtain ⟨a,⟨ha,hea⟩,hle⟩ := cp.exists_isGreatest ⟨0,left_mem_Icc.mpr hT,hz⟩
  change w a = 0 at hea
  have hn (s : ℝ) (hs : s ∈ Icc 0 T) : 0 ≤ w s :=
    hz.symm.trans_le (increasing h (left_mem_Icc.mpr hT) hs hs.1)
  refine ⟨a,ha,?_,?_⟩
  · intro s hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans ha.2⟩
    exact ((increasing h hs' ha hs.2).trans_eq hea).antisymm (hn s hs')
  · intro s hs
    have hs' : s ∈ Icc 0 T := ⟨ha.1.trans hs.1.le,hs.2⟩
    exact lt_of_le_of_ne (hn s hs') fun e => not_le_of_gt hs.1 (hle ⟨hs',e.symm⟩)

theorem classify (hb : 0 ≤ b) (hT : 0 ≤ T) (h : History b T w) (hz : w 0 = 0) :
    ∃ a ∈ Icc 0 T, ∀ t ∈ Icc 0 T, w t = b * start (t - a) := by
  obtain ⟨a,ha,hz',hp⟩ := last_zero hT h hz
  refine ⟨a,ha,fun t ht => ?_⟩
  rcases le_or_gt t a with he|he
  · simp [hz' t ⟨ht.1,he⟩, start, max_eq_right (sub_nonpos.mpr he)]
  · have hs := active hb h ha.1 he.le ht.2 fun _ hs => hp _ ⟨hs.1,hs.2.le.trans ht.2⟩
    rw [hz' a (right_mem_Icc.mpr ha.1), Real.sqrt_zero, zero_add] at hs
    rw [← Real.sq_sqrt (hp t ⟨he,ht.2⟩).le, hs, mul_pow, Real.sq_sqrt hb, start,
      max_eq_left (sub_nonneg.mpr he.le)]

theorem start_range {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    start (t-a) ∈ Icc 0 (t^2) :=
  ⟨sq_nonneg _, pow_le_pow_left₀ (le_max_right _ _)
    (max_le (sub_le_self _ ha) ht) 2⟩

theorem start_fills (hT : 0 ≤ T) {q : ℝ} (hq : q ∈ Icc 0 (b * T^2)) :
    ∃ a ∈ Icc 0 T, b * start (T - a) = q := by
  have h : Continuous (fun a => b * start (T-a)) :=
    continuous_const.mul (start_smooth.continuous.comp (continuous_const.sub continuous_id))
  exact intermediate_value_Icc' hT h.continuousOn
    (show q ∈ Icc (b * start (T-T)) (b * start (T-0)) by
      simpa [start, max_eq_left hT] using hq)

end Kasumi.Evolve
#print axioms Kasumi.Evolve.start_rate
#print axioms Kasumi.Evolve.start_smooth
#print axioms Kasumi.Evolve.increasing
#print axioms Kasumi.Evolve.active
#print axioms Kasumi.Evolve.last_zero
#print axioms Kasumi.Evolve.classify
#print axioms Kasumi.Evolve.start_range
#print axioms Kasumi.Evolve.start_fills
