import power_gap

/-! Failure of the terminal test for long horizons.

For every B ≥ 1 and T ≥ 8, a whole interval of endpoint gaps gives
a larger diameter at time 1 than at time T. The interval reaches
the critical value from below. Thus even the strict local test
cannot ensure global maximality. The lower bound 8 on the horizon
is sufficient for this construction. No optimality is asserted. -/

noncomputable section
namespace Kasumi.Onset.Power
open Entropy Set

variable {B T m : ℝ}

theorem signal_gap (h : 1 ≤ B) (hm : m ∈ Ioo 0 (clock T)) :
    gap B (clock T) (signal B m/2) 0 = m := by
  have s := (clock_box T).1
  have p := increasing h ⟨le_rfl,by norm_num⟩ ⟨hm.1.le,hm.2.le.trans (clock_box T).2⟩ hm.1
  rw [signal_zero h] at p
  have e := (half_pos p).le
  have u : 2 * (signal B m/2) = signal B m := by ring
  refine le_antisymm ((endpoint_le h (clock_box T) e ⟨hm.1.le,hm.2⟩).mpr u.le) ?_
  refine (gap_le_iff h (clock_box T) e ⟨le_rfl,s⟩ hm.1.le).mpr ⟨by simpa using hm.2.le,?_⟩
  rw [zero_add,show rise B ((0:ℝ)^2) = 0 from signal_zero h,sub_zero,u]
  exact le_rfl

theorem threshold_value (h : 1 ≤ B) (hl : 1 < T) :
    gap B (clock T) (threshold B T) 0 = critical T :=
  signal_gap h (critical_range hl)

/-- At time one the activation lag is at most 1/8. A displacement
of 3m² fits both the available space and the entropy budget. -/
theorem unit_cost_lower (h : 1 ≤ B) (hl : 1 < T) (em : m ∈ Ioo 0 (clock T)) (hs : m ≤ 1/32) :
    (3/8) * m^2 ≤ cost B T (signal B m/2) 1 := by
  have hr := clock_box T
  have epos := increasing h ⟨le_rfl,by norm_num⟩ ⟨em.1.le,em.2.le.trans hr.2⟩ em.1
  rw [signal_zero h] at epos
  let d := clock T-clock 1
  let x := 3*m^2
  have hm : 0 < m := em.1
  have e : (0:ℝ) < m^2 := by positivity
  have hd : d ∈ Icc 0 (clock T) := clock_lag ⟨zero_le_one,hl.le⟩
  have c : d = clock T-1/8 := by unfold d;norm_num [clock]
  have r : x < 1/60 := by
    unfold x
    linarith only [pow_le_pow_left₀ hm.le (show m ≤ 1/32 from hs) 2]
  have l : 0 ≤ x := by unfold x;positivity
  have p : d+x ≤ clock T := by rw [c];linarith only [r]
  have b : 5/4*((d+x)^2-d^2) < m^2 := by
    have y := mul_lt_mul_of_pos_right (show 2*d+x < 4/15 by linarith only [c,r,hr.2]) e
    rw [show (d+x)^2-d^2 = 3*(2*d+x)*m^2 by unfold x;ring]
    linarith only [y]
  have v : rise B ((d+x)^2)-rise B (d^2) ≤ 2*(signal B m/2) := by
    have a : 2*(signal B m/2) = rise B (m^2)-rise B 0 := by
      rw [rise_zero (one_pos.trans_le h),sub_zero]
      unfold signal
      ring
    rw [a]
    apply le_of_not_gt
    intro q
    have i := compare_increments h hr ⟨le_rfl,sq_nonneg _⟩
      ⟨sq_nonneg _,pow_le_pow_left₀ hm.le em.2.le 2⟩
      ⟨sq_nonneg _,pow_le_pow_left₀ hd.1 hd.2 2⟩
      ⟨sq_nonneg _,pow_le_pow_left₀ (add_nonneg hd.1 l) p 2⟩
      (pow_le_pow_left₀ hd.1 (le_add_of_nonneg_right l) 2) q.le
    rw [sub_zero] at i
    exact (not_le.mpr b) i
  have f := (gap_le_iff h hr (half_pos epos).le hd l).mpr ⟨p,v⟩
  rw [cost,show rate 1 = 1/8 by norm_num [rate]]
  change 3/8*m^2 ≤ 1/8 * gap B (clock T) (signal B m/2) d
  unfold x at f
  linarith only [f]

theorem decline_bound (ht : 8 ≤ T) : decline T < 189/512 := by
  have hp : 0 < T := by linarith only [ht]
  have a := sub_nonneg.mpr ht
  rw [decline,div_lt_iff₀ (by positivity)]
  linarith only [a,sq_nonneg (T-8),pow_nonneg a 3]

/-- The clock at the terminal time yields a smaller cost because
189/512 = (3/8) (63/64). -/
theorem late_window (h : 1 ≤ B) (ht : 8 ≤ T) (hm : m ∈ Icc (63/64*critical T) (critical T)) :
    cost B T (signal B m/2) T < cost B T (signal B m/2) 1 := by
  have hl : 1 < T := by linarith only [ht]
  have c := critical_range hl
  have p : 0 < m := (mul_pos (by norm_num) c.1).trans_le hm.1
  have em : m ∈ Ioo 0 (clock T) := ⟨p,hm.2.trans_lt c.2⟩
  have a : decline T * critical T = rate T := mul_div_cancel₀ _ (decline_pos hl).ne'
  have b : critical T ≤ 1/32 := by
    rw [critical_formula hl,div_le_iff₀ (by nlinarith only [hl] : 0 < 3*T^2-1)]
    nlinarith only [ht,(clock_box T).2]
  have r := mul_lt_mul_of_pos_right (decline_bound ht) c.1
  have j : rate T < 3/8*m := by linarith only [r,hm.1,a]
  rw [endpoint,signal_gap h em]
  exact (mul_lt_mul_of_pos_right j p).trans_le (by
    rw [mul_assoc,← sq]
    exact unit_cost_lower h hl em (hm.2.trans b))

/-- Equality in the local test can coexist with a larger earlier value. -/
theorem late (h : 1 ≤ B) (ht : 8 ≤ T) :
    decline T * gap B (clock T) (threshold B T) 0 = rate T ∧
    cost B T (threshold B T) T < cost B T (threshold B T) 1 := by
  have hl : 1 < T := by linarith only [ht]
  rw [threshold_value h hl]
  exact ⟨mul_div_cancel₀ _ (decline_pos hl).ne', late_window h ht
    ⟨mul_le_of_le_one_left (critical_range hl).1.le (by norm_num),le_rfl⟩⟩

/-- Even strict slack in the local test does not suffice beyond the turn. -/
theorem strict_late (h : 1 ≤ B) (ht : 8 ≤ T) :
    let η := signal B (63/64 * critical T)/2
    turn < T ∧ η ∈ Ioo 0 (threshold B T) ∧ (1:ℝ) ∈ Icc 0 T ∧
    decline T * gap B (clock T) η 0 < rate T ∧
    cost B T η T < cost B T η 1 := by
  have hl : 1 < T := by linarith only [ht]
  have c := critical_range hl
  let m := 63/64*critical T
  have p : 0 < m := mul_pos (by norm_num) c.1
  have q : m < critical T := mul_lt_of_lt_one_left c.1 (by norm_num)
  have em : m ∈ Ioo 0 (clock T) := ⟨p,q.trans c.2⟩
  have s : critical T ∈ Icc (0:ℝ) (1/4) := ⟨c.1.le,c.2.le.trans (clock_box T).2⟩
  have u : m ∈ Icc (0:ℝ) (1/4) := ⟨p.le,q.le.trans s.2⟩
  have j := increasing h ⟨le_rfl,by norm_num⟩ u p
  rw [signal_zero h] at j
  have a : turn < T := by
    have b : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
    nlinarith only [ht,b,turn_square]
  refine ⟨a,⟨half_pos j,div_lt_div_of_pos_right (increasing h u s q) (by norm_num)⟩,
    ⟨zero_le_one,hl.le⟩,?_,late_window h ht ⟨le_rfl,q.le⟩⟩
  rw [signal_gap h em]
  exact (mul_lt_mul_of_pos_left q (decline_pos hl)).trans_eq (mul_div_cancel₀ _ (decline_pos hl).ne')

end Kasumi.Onset.Power
end

#print axioms Kasumi.Onset.Power.signal_gap
#print axioms Kasumi.Onset.Power.threshold_value
#print axioms Kasumi.Onset.Power.unit_cost_lower
#print axioms Kasumi.Onset.Power.decline_bound
#print axioms Kasumi.Onset.Power.late_window
#print axioms Kasumi.Onset.Power.late
#print axioms Kasumi.Onset.Power.strict_late
