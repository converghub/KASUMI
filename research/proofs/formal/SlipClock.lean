import EulerRay
import Rectangle

/-! A unilateral quadratic departure from exponential decay. The derivative
at the departure time is the same from both sides. -/
noncomputable section
namespace Kasumi.SlipClock
open Set Filter

def d (t : ℝ) := Real.exp (-t)
def gain (x w : ℝ) := 1 + 2 * Real.sqrt |w * (x - w)|
def slip (c t : ℝ) := d t / (1 + (max (c - d t) 0)^2)
def accumulated (w : ℝ) := 2 * (1 - w^2)

theorem d_pos (t : ℝ) : 0 < d t := Real.exp_pos _

theorem d_le (t : ℝ) (ht : 0 ≤ t) : d t ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)

theorem d_zero : d 0 = 1 := by simp [d]

theorem d_rate (t : ℝ) : HasDerivAt d (-d t) t := by
  simpa [d] using (hasDerivAt_id' t).neg.exp

theorem gain_ge (x w : ℝ) : 1 ≤ gain x w :=
  le_add_of_nonneg_right (by positivity)

theorem slip_pos (c t : ℝ) : 0 < slip c t :=
  div_pos (d_pos t) (by positivity)

theorem slip_le (c t : ℝ) : slip c t ≤ d t :=
  div_le_self (d_pos t).le (le_add_of_nonneg_right (sq_nonneg _))

theorem slip_zero (c : ℝ) (hc : c ≤ 1) : slip c 0 = 1 := by
  simp [slip, d_zero, max_eq_right (sub_nonpos.mpr hc)]

theorem ramp_rate (x : ℝ) :
    HasDerivAt (fun u : ℝ => (max u 0)^2) (2 * max x 0) x := by
  have hp : HasDerivAt (fun u : ℝ => u^2) (2*x) x := by
    simpa using (hasDerivAt_id' x).pow 2
  rcases lt_trichotomy x 0 with h|rfl|h
  · rw [max_eq_right h.le, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with u hu
    simp [max_eq_right hu.le]
  · rw [max_self, mul_zero]
    rw [mul_zero] at hp
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    apply HasDerivWithinAt.union
    · exact (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt.congr
        (fun u hu => by simp [max_eq_right (show u ≤ 0 from hu)]) (by simp)
    exact hp.hasDerivWithinAt.congr
      (fun u hu => by rw [max_eq_left (show 0 ≤ u from hu)]) (by simp)
  rw [max_eq_left h.le]
  apply hp.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with u hu
  rw [max_eq_left hu.le]

theorem gain_slip (c t : ℝ) :
    gain (d t) (slip c t) = 1 + 2 * (slip c t * max (c - d t) 0) := by
  have hd : 0 < 1 + (max (c - d t) 0)^2 := by positivity
  have he : slip c t * (d t - slip c t) = (slip c t * max (c - d t) 0)^2 := by
    unfold slip
    field_simp
    ring
  rw [gain, he, abs_of_nonneg (sq_nonneg _),
    Real.sqrt_sq (mul_nonneg (slip_pos c t).le (le_max_right _ _))]

theorem slip_rate (c t : ℝ) :
    HasDerivAt (slip c) (-(gain (d t) (slip c t)) * slip c t) t := by
  have hd : 0 < 1 + (max (c - d t) 0)^2 := by positivity
  have hq := ((ramp_rate (c - d t)).comp t ((d_rate t).const_sub c)).const_add 1
  rw [gain_slip]
  convert (d_rate t).div hq hd.ne' using 1
  simp only [slip, Function.comp_apply, neg_neg]
  field_simp
  ring

theorem delayed (c t : ℝ) (hc : c ≤ d t) : slip c t = d t := by
  simp [slip, max_eq_right (sub_nonpos.mpr hc)]

theorem split (t : ℝ) (ht : 0 < t) : slip 1 t < slip 0 t := by
  have h : d t < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  rw [delayed 0 t (d_pos t).le, slip, max_eq_left (sub_nonneg.mpr h.le)]
  exact div_lt_self (d_pos t) (lt_add_of_pos_right _ (sq_pos_of_pos (sub_pos.mpr h)))

theorem heat_gap (t : ℝ) (ht : 0 < t) :
    accumulated (slip 0 t) < accumulated (slip 1 t) := by
  unfold accumulated
  exact mul_lt_mul_of_pos_left
    (sub_lt_sub_left (pow_lt_pow_left₀ (split t ht) (slip_pos 1 t).le (by decide : 2 ≠ 0)) _)
    (by norm_num)

theorem integral (c t : ℝ) (hc : c ≤ 1) :
    (∫ s in (0:ℝ)..t, 4 * gain (d s) (slip c s) * slip c s ^ 2) = accumulated (slip c t) := by
  have hd (s : ℝ) : HasDerivAt (fun r => accumulated (slip c r))
      (4 * gain (d s) (slip c s) * slip c s ^ 2) s := by
    convert (((slip_rate c s).pow 2).const_sub 1).const_mul 2 using 1
    norm_num
    ring
  have hdc : Continuous d := continuous_iff_continuousAt.mpr fun s => (d_rate s).continuousAt
  have hsc : Continuous (slip c) :=
    continuous_iff_continuousAt.mpr fun s => (slip_rate c s).continuousAt
  have hi : Continuous (fun s => 4 * gain (d s) (slip c s) * slip c s ^ 2) := by
    unfold gain
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hi.intervalIntegrable _ _), slip_zero c hc]
  simp [accumulated]

end Kasumi.SlipClock
#print axioms Kasumi.SlipClock.d_pos
#print axioms Kasumi.SlipClock.d_le
#print axioms Kasumi.SlipClock.d_zero
#print axioms Kasumi.SlipClock.d_rate
#print axioms Kasumi.SlipClock.gain_ge
#print axioms Kasumi.SlipClock.slip_pos
#print axioms Kasumi.SlipClock.slip_le
#print axioms Kasumi.SlipClock.slip_zero
#print axioms Kasumi.SlipClock.ramp_rate
#print axioms Kasumi.SlipClock.gain_slip
#print axioms Kasumi.SlipClock.slip_rate
#print axioms Kasumi.SlipClock.delayed
#print axioms Kasumi.SlipClock.split
#print axioms Kasumi.SlipClock.heat_gap
#print axioms Kasumi.SlipClock.integral
