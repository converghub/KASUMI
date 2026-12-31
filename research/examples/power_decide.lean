import power_threshold
import power_decide_sign

/-! Exact terminal and threshold decisions from rational amplitude data.

The Boolean operations use rational arithmetic and signed Euclidean
division. Correctness includes the full terminal amplitude, zero
noise, repeated critical points, and equality at the sharp threshold.
A real noise level enters only through its terminal amplitude. -/

namespace Kasumi.Onset.Power.Decision
open Set Filter Polynomial
open scoped Topology

section Data
open Entropy

def crestPoint : Point := ⟨0,1,1/3⟩
def clockQ (T : ℚ) := (1/4)*T^2/(1+T^2)
def rateQ (T : ℚ) := T/(2*(1+T^2)^2)
def criticalQ (T : ℚ) := 2*clockQ T/(3*T^2-1)
def thermal (B u : ℚ) := (B+u)*(B+(1-u))
def late (T : ℚ) := decide (4 < 3*(T^2-1)^2)

def w : Coeffs := [1,0,1,0]
def cubic : Coeffs := [1,0,0,0]
def lag (T : ℚ) := minus (weighted (clockQ T) w) (weighted (1/4) cubic)
def ratio (T : ℚ) := weighted (2*rateQ T) [1,0,3,0,3,0,1]
def block (B : ℚ) (q : Coeffs) :=
  let a := times w w
  let b := times q q
  times (plus (weighted B a) b) (minus (weighted (B+1) a) b)

/-- Rational coefficients of the degree-at-most-24 sign polynomial. -/
def record (B T m : ℚ) :=
  minus (weighted (thermal B 0) (block B (plus (lag T) (weighted m (ratio T)))))
    (weighted (thermal B (m^2)) (block B (lag T)))

theorem crest_point : point crestPoint = crest := by simp [point,unpack,crestPoint,crest]

theorem clock_real (T : ℚ) : (clockQ T:ℝ) = clock T := by
  rw [clockQ,clock]
  push_cast
  rfl

theorem rate_real (T : ℚ) : (rateQ T:ℝ) = rate T := by
  simp [rateQ,rate]

theorem critical_real {T : ℚ} (h : 1 < (T:ℝ)) : (criticalQ T:ℝ) = critical T := by
  rw [criticalQ,critical_formula h]
  push_cast
  rw [clock_real]

theorem thermal_real (B u : ℚ) : (thermal B u:ℝ) = product B u := by
  simp [thermal,product]

theorem late_iff {T : ℚ} (h : 1 < (T:ℝ)) : late T = true ↔ turn < (T:ℝ) := by
  rw [late,decide_eq_true_eq]
  have e : 0 < (T:ℝ)^2-1 := by nlinarith
  have f : 0 < 2*Real.sqrt 3/3 := by positivity
  have v : 3*(2*Real.sqrt 3/3)^2 = 4 := by
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have u : 4 < 3*((T:ℝ)^2-1)^2 ↔ turn < (T:ℝ) := by
    rw [← v,mul_lt_mul_iff_of_pos_left (by norm_num),
      pow_lt_pow_iff_left₀ f.le e.le (by decide : (2:ℕ) ≠ 0),lt_sub_iff_add_lt',← turn_square,
      pow_lt_pow_iff_left₀ turn_pos.le (zero_lt_one.trans h).le (by decide : (2:ℕ) ≠ 0)]
  exact_mod_cast u

theorem time_weight : poly w = timeWeight := by
  simp [w,poly,timeWeight]
  ring

theorem lag_real (T : ℚ) : poly (lag T) = lagNumerator T := by
  have q : poly cubic = X^3 := by simp [poly,cubic]
  rw [lag,poly_minus,poly_weighted,poly_weighted,time_weight,q,clock_real,lagNumerator]
  push_cast
  rfl

theorem ratio_real (T : ℚ) : poly (ratio T) = ratioNumerator T := by
  have q : poly [1,0,3,0,3,0,1] = (1+X^2)^3 := by
    simp [poly,map_ofNat]
    ring
  rw [ratio,poly_weighted,q,ratioNumerator,Rat.cast_mul,Rat.cast_ofNat,rate_real]

theorem block_real (B : ℚ) (p : Coeffs) : poly (block B p) = quartic B (poly p) := by
  simp only [block,poly_times,poly_plus,poly_minus,poly_weighted,time_weight,Rat.cast_add,
    Rat.cast_one,quartic,pow_two]

theorem record_real (B T m : ℚ) : poly (record B T m) = testPoly B T m := by
  simp only [record,poly_minus,poly_weighted,poly_plus,block_real,lag_real,ratio_real,
    thermal_real,Rat.cast_zero,Rat.cast_pow,testPoly]
  rw [mul_comm (C (m:ℝ))]

theorem site_eq (T : ℚ) (p : ℝ[X]) :
    sites crestPoint (rat T) p = samples T p := by simp only [sites,crest_point,rat_value,samples]

end Data

section DecisionRule

variable {B T m : ℚ}

/-- Low-level predicate on the amplitude, used only for T > 1. -/
def passQ (B T m : ℚ) : Bool :=
  decide (m ≤ criticalQ T) && (!late T || rapid crestPoint (rat T) (record B T m))

def contactQ (B T m : ℚ) : Bool :=
  decide (0 < m) && (decide (m = criticalQ T) || (late T && touches crestPoint (rat T) (record B T m)))

def valid (B T m : ℚ) : Bool := decide (1 ≤ B ∧ 0 < T ∧ 0 ≤ m ∧ m ≤ clockQ T)

/-- Whether terminal cost is globally maximal for the indicated
amplitude. Outside the input domain the answer is absent. -/
def terminal (B T m : ℚ) : Option Bool :=
  if valid B T m then some (decide (T ≤ 1) || passQ B T m) else none

/-- Whether the corresponding noise is the largest permitting the
terminal maximum. No such noise exists for short horizons T ≤ 1. -/
def boundary (B T m : ℚ) : Option Bool :=
  if valid B T m then
    some (decide (1 < T) && (passQ B T m && contactQ B T m))
  else none

theorem tests_real (hT : 1 < (T:ℝ)) :
    rapid crestPoint (rat T) (record B T m) = true ↔
      ∀ z ∈ samples T (testPoly B T m), 0 ≤ (testPoly B T m).eval z := by
  rw [rapid_iff (by norm_num [crestPoint]) (by simp [rat])
    (by rw [crest_point,rat_value]; exact crest_small.trans hT),record_real,crest_point,rat_value,
    sign_test (crest_small.trans hT).le (test_right (zero_lt_one.trans hT) B m).ge]

theorem touches_real (hT : 1 < (T:ℝ)) :
    touches crestPoint (rat T) (record B T m) = true ↔
      ∃ z ∈ samples T (testPoly B T m), (testPoly B T m).eval z = 0 := by
  rw [touches_iff (by norm_num [crestPoint]) (by simp [rat])
    (by rw [crest_point,rat_value]; exact crest_small.trans hT),record_real,site_eq]

theorem pass_real (hT : 1 < (T:ℝ)) :
    passQ B T m = true ↔ passes B T m := by
  rw [passQ,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,late_iff hT,tests_real hT,passes,← Rat.cast_le (K:=ℝ),critical_real hT,
    imp_iff_not_or]

theorem contact_real (hT : 1 < (T:ℝ)) (hm : 0 < (m:ℝ)) :
    contactQ B T m = true ↔ (m:ℝ) = critical T ∨
      (turn < (T:ℝ) ∧ ∃ z ∈ samples T (testPoly B T m), (testPoly B T m).eval z = 0) := by
  rw [contactQ,Bool.and_eq_true,decide_eq_true_eq,and_iff_right (Rat.cast_pos.mp hm),
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,late_iff hT,
    touches_real hT,← critical_real hT,Rat.cast_inj]

theorem pass_cutoff (h : 1 ≤ (B:ℝ)) (hT : 1 < (T:ℝ)) (hm : 0 ≤ (m:ℝ)) :
    passQ B T m = true ↔ (m:ℝ) ≤ cutoff B T :=
  (pass_real hT).trans (passes_iff h hT hm)

theorem contact_cutoff (h : 1 ≤ (B:ℝ)) (hT : 1 < (T:ℝ)) (hm : 0 ≤ (m:ℝ)) :
    (passQ B T m && contactQ B T m) = true ↔ (m:ℝ) = cutoff B T := by
  rcases hm.eq_or_lt with z|z
  · have e : m = 0 := by exact_mod_cast z.symm
    have v := cutoff_positive h hT
    subst m
    simp [contactQ,v.ne]
  rw [Bool.and_eq_true,pass_real hT,contact_real hT z,cutoff_certificate h hT z]

theorem valid_real :
    valid B T m = true ↔
      1 ≤ (B:ℝ) ∧ 0 < (T:ℝ) ∧ (m:ℝ) ∈ Icc 0 (clock T) := by
  rw [valid,decide_eq_true_eq,mem_Icc,← clock_real]
  norm_cast

theorem no_answer :
    (terminal B T m = none ↔ valid B T m = false) ∧
    (boundary B T m = none ↔ valid B T m = false) := by
  cases e : valid B T m <;> simp [terminal,boundary,e]

end DecisionRule

section Exact

variable {B T m : ℚ}

/-- The input can also be the observed amplitude gap, including
a saturated measurement with more than one possible noise level. -/
theorem measured (h : 1 ≤ (B:ℝ)) (hT : 0 < (T:ℝ)) {η : ℝ} (he : 0 ≤ η)
    (e : (m:ℝ) = gap B (clock T) η 0) :
    terminal B T m = some true ↔ ∀ t ∈ Icc 0 (T:ℝ), cost B T η t ≤ cost B T η T := by
  have a : (m:ℝ) ∈ Icc 0 (clock T) := by
    rw [e]
    simpa only [sub_zero] using gap_range h (clock_box T) he (d:=0) ⟨le_rfl,(clock_box T).1⟩
  rw [terminal,if_pos (valid_real.mpr ⟨h,hT,a⟩),Option.some.injEq,Bool.or_eq_true,
    decide_eq_true_eq,finite_iff h hT he,← e]
  rcases le_or_gt (T:ℝ) 1 with b|b
  · exact iff_of_true (.inl (by exact_mod_cast b)) (.inl b)
  rw [pass_real b]
  norm_cast

/-- Exact at both endpoints of the input interval, including zero
and the full terminal clock. The noise is represented by its amplitude. -/
theorem terminal_exact (hv : valid B T m = true) :
    terminal B T m = some true ↔
      ∀ t ∈ Icc 0 (T:ℝ), cost B T (signal B m/2) t ≤ cost B T (signal B m/2) T := by
  obtain ⟨h,hT,hm⟩ := valid_real.mp hv
  have k : (m:ℝ) ∈ Icc 0 (1/4:ℝ) := Icc_subset_Icc_right (clock_box _).2 hm
  have y := (increasing h).monotoneOn ⟨le_rfl,by norm_num⟩ k k.1
  rw [signal_zero h] at y
  rw [terminal,if_pos hv,Option.some.injEq,Bool.or_eq_true,decide_eq_true_eq,
    all_times h hT (div_nonneg y zero_le_two)]
  rcases le_or_gt (T:ℝ) 1 with b|b
  · exact iff_of_true (.inl (by exact_mod_cast b)) (.inl b)
  have u := Icc_subset_Icc_right (clock_box _).2 (Ico_subset_Icc_self (cutoff_range h b))
  rw [pass_cutoff h b hm.1,noiseLimit,div_le_div_iff_of_pos_right (by norm_num),
    (increasing h).le_iff_le k u]
  norm_cast

theorem terminal_negative (hv : valid B T m = true) :
    terminal B T m = some false ↔
      ∃ t ∈ Icc 0 (T:ℝ), cost B T (signal B m/2) T < cost B T (signal B m/2) t := by
  have e : terminal B T m = some false ↔ ¬terminal B T m = some true := by
    rw [terminal,if_pos hv]
    cases decide (T ≤ 1) || passQ B T m <;> simp
  rw [e,terminal_exact hv]
  push_neg
  rfl

theorem boundary_exact (hv : valid B T m = true) :
    boundary B T m = some true ↔
      IsGreatest {η : ℝ | 0 ≤ η ∧ ∀ t ∈ Icc 0 (T:ℝ), cost B T η t ≤ cost B T η T}
        (signal B m / 2) := by
  obtain ⟨h,hT,hm⟩ := valid_real.mp hv
  rw [boundary,if_pos hv,Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq]
  rcases le_or_gt (T:ℝ) 1 with b|b
  · have g : T ≤ 1 := by exact_mod_cast b
    refine iff_of_false (fun k => (not_lt.mpr g) k.1) (fun k => ?_)
    have v := k.1.1
    have t : signal B m/2 + 1 ≤ signal B m/2 := k.2 ⟨by linarith only [v],
      fun _ ht => early h hT b (by linarith only [v]) ht⟩
    linarith only [t]
  have l : 1 < T := by exact_mod_cast b
  rw [and_iff_right l,contact_cutoff h b hm.1]
  have f := noise_greatest h b
  refine ⟨fun e => by rw [e]; exact f,fun v => ?_⟩
  have e := v.unique f
  rw [noiseLimit,div_left_inj' (by norm_num : (2:ℝ) ≠ 0)] at e
  exact (increasing h).injOn (Icc_subset_Icc_right (clock_box _).2 hm)
    (Icc_subset_Icc_right (clock_box _).2 (Ico_subset_Icc_self (cutoff_range h b))) e

end Exact

end Kasumi.Onset.Power.Decision

#print axioms Kasumi.Onset.Power.Decision.crest_point
#print axioms Kasumi.Onset.Power.Decision.clock_real
#print axioms Kasumi.Onset.Power.Decision.rate_real
#print axioms Kasumi.Onset.Power.Decision.critical_real
#print axioms Kasumi.Onset.Power.Decision.thermal_real
#print axioms Kasumi.Onset.Power.Decision.late_iff
#print axioms Kasumi.Onset.Power.Decision.time_weight
#print axioms Kasumi.Onset.Power.Decision.lag_real
#print axioms Kasumi.Onset.Power.Decision.ratio_real
#print axioms Kasumi.Onset.Power.Decision.block_real
#print axioms Kasumi.Onset.Power.Decision.record_real
#print axioms Kasumi.Onset.Power.Decision.site_eq
#print axioms Kasumi.Onset.Power.Decision.tests_real
#print axioms Kasumi.Onset.Power.Decision.touches_real
#print axioms Kasumi.Onset.Power.Decision.pass_real
#print axioms Kasumi.Onset.Power.Decision.contact_real
#print axioms Kasumi.Onset.Power.Decision.pass_cutoff
#print axioms Kasumi.Onset.Power.Decision.contact_cutoff
#print axioms Kasumi.Onset.Power.Decision.valid_real
#print axioms Kasumi.Onset.Power.Decision.no_answer
#print axioms Kasumi.Onset.Power.Decision.measured
#print axioms Kasumi.Onset.Power.Decision.terminal_exact
#print axioms Kasumi.Onset.Power.Decision.terminal_negative
#print axioms Kasumi.Onset.Power.Decision.boundary_exact
