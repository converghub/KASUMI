import power_decide_search

/-! An exact global cost comparison and a certified rational optimizer.

The capacity inequality prevents comparisons outside the admissible
range. An independent polynomial compares the entropy factors.
On rejection the algorithm constructs a strictly earlier rational
witness. At arbitrary precision it also returns a rational time with
certified cost loss, including for a saturated terminal measurement.
An exact thermal test recognizes the global ceiling at time one. -/

namespace Kasumi.Onset.Power.Decision
open Set Filter Polynomial
open scoped Topology

section Reading

open Entropy
variable {B R m η d x : ℝ}

theorem clipped_signal (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4)) (he : 0 ≤ η) :
    signal B (gap B R η 0) = min (signal B R) (2*η) := by
  have t := high_reading h hr he (d:=0) ⟨le_rfl,hr.1⟩
  have w : gap B R η 0 ^ 2 = high B R η 0 := by
    rw [gap,sub_zero,Real.sq_sqrt ((sq_nonneg _).trans t.1.1)]
  rw [signal,w,t.2,show rise B ((0:ℝ)^2) = 0 from signal_zero h,zero_add]
  rfl

theorem canonical (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4)) (hm : m ∈ Icc 0 R) :
    0 ≤ signal B m / 2 ∧ m = gap B R (signal B m / 2) 0 := by
  have k := Icc_subset_Icc_right hr.2 hm
  have a := (increasing h).monotoneOn ⟨le_rfl,by norm_num⟩ k k.1
  rw [signal_zero h] at a
  have he := div_nonneg a zero_le_two
  have u := gap_range h hr he (d:=0) ⟨le_rfl,hr.1⟩
  rw [sub_zero] at u
  refine ⟨he,(increasing h).injOn k (Icc_subset_Icc_right hr.2 u) ?_⟩
  rw [clipped_signal h hr he,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    min_eq_right ((increasing h).monotoneOn k hr hm.2)]

theorem exceeds_gap (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4)) (he : 0 ≤ η)
    (eq : m = gap B R η 0) (hd : d ∈ Icc 0 R) (hx : 0 ≤ x) (r : d+x < R) :
    x < gap B R η d ↔ product B 0 * product B ((d+x)^2) < product B (m^2) * product B (d^2) := by
  have p := one_pos.trans_le h
  have hg := gap_range h hr he (d:=0) ⟨le_rfl,hr.1⟩
  rw [← eq,sub_zero] at hg
  have a := product_pos p (square (Icc_subset_Icc_right hr.2 hg))
  have b := product_pos p (u:=0) ⟨le_rfl,by norm_num⟩
  have md := Icc_subset_Icc_right hr.2 hd
  have mu : d+x ∈ Icc (0:ℝ) (1/4) := ⟨add_nonneg hd.1 hx,r.le.trans hr.2⟩
  have c := product_pos p (square md)
  have w := product_pos p (square mu)
  have v := (increasing h).monotoneOn ⟨le_rfl,by norm_num⟩ md md.1
  rw [signal_zero h] at v
  have l : signal B (d+x) - signal B d < signal B R :=
    (sub_le_self _ v).trans_lt (increasing h mu hr r)
  have f : signal B m = min (signal B R) (2*η) := eq.symm ▸ clipped_signal h hr he
  have cut : signal B (d+x) - signal B d < signal B m ↔
      signal B (d+x) - signal B d < 2*η := by rw [f,lt_min_iff,and_iff_right l]
  rw [← not_le,entropy_bound h hr he hd hx r,not_le,← cut]
  unfold signal
  rw [rise_diff p (square md) (square mu),rise,
    Real.log_lt_log_iff (div_pos w c) (div_pos a b),div_lt_div_iff₀ c b,
    mul_comm (product B 0)]

end Reading

section Price

open Entropy
variable {B T m c : ℚ} {η t : ℝ}

def sextic : Coeffs := [1,0,3,0,3,0,1]

def capacityQ (c : ℚ) := minus cubic (weighted (8*c) sextic)

def excessQ (B T m c : ℚ) :=
  minus (weighted (thermal B (m^2)) (block B (lag T)))
    (weighted (thermal B 0) (block B (plus (lag T) (weighted (2*c) sextic))))

/-- Discard a prefix dominated by the crest when the horizon is at
least one. The dyadic lower endpoint is always below the crest. -/
def firstQ (T : ℚ) := if 1 ≤ T then (1/2:ℚ) else 0

theorem first_nonneg (T : ℚ) : 0 ≤ firstQ T := by unfold firstQ; split <;> norm_num

theorem first_inside (hT : 0 < (T:ℝ)) : firstQ T < T := by
  rw [firstQ]
  split
  next u => exact lt_of_lt_of_le (by norm_num) u
  exact Rat.cast_pos.mp hT

theorem first_peak (h : 1 ≤ (B:ℝ)) (he : 0 ≤ η) (v : ℝ) :
    (∃ z ∈ Icc (firstQ T:ℝ) (T:ℝ), v < cost B T η z) ↔
      ∃ z ∈ Icc 0 (T:ℝ), v < cost B T η z := by
  refine ⟨fun ⟨t,ht,u⟩ =>
    ⟨t,Icc_subset_Icc_left (Rat.cast_nonneg.mpr (first_nonneg T)) ht,u⟩,?_⟩
  rintro ⟨t,ht,u⟩
  rw [firstQ]
  split
  next e =>
    have l : (↑((1/2:ℚ)):ℝ) ≤ crest := by
      push_cast
      nlinarith only [crest_pos,crest_sq]
    have b : crest ≤ (T:ℝ) := crest_small.le.trans (by exact_mod_cast e)
    rcases le_total t crest with a|a
    · exact ⟨crest,⟨l,b⟩,u.trans_le (before_crest h he b ⟨ht.1,a⟩)⟩
    exact ⟨t,⟨l.trans a,ht.2⟩,u⟩
  exact ⟨t,by simpa using ht,u⟩

def beats (B T m c : ℚ) := reachable (capacityQ c) (excessQ B T m c) (firstQ T) T

def winningTime (B T m c : ℚ) := witness (capacityQ c) (excessQ B T m c) (firstQ T) T

theorem sextic_formula : poly sextic = (1+X^2)^3 := by
  simp [sextic,poly,map_ofNat]
  ring

theorem capacity_sign (c : ℚ) (t : ℝ) :
    0 < (poly (capacityQ c)).eval t ↔ (c:ℝ) < rate t * clock t := by
  have q : poly cubic = X^3 := by simp [poly,cubic]
  have r : 0 < 1+t^2 := by positivity
  have e : (poly (capacityQ c)).eval t = 8*(1+t^2)^3*(rate t*clock t-c) := by
    rw [capacityQ,poly_minus,poly_weighted,sextic_formula,q,eval_sub,eval_pow,eval_X,
      eval_mul,eval_C,eval_pow,eval_add,eval_one,eval_pow,eval_X,clock,rate]
    push_cast
    field_simp
    ring
  rw [e,mul_pos_iff_of_pos_left (by positivity),sub_pos]

theorem excess_sign (B T m c : ℚ) (ht : 0 < t) :
    0 < (poly (excessQ B T m c)).eval t ↔ product B 0 *
      product B ((clock T-clock t+(c:ℝ)/rate t)^2) <
      product B ((m:ℝ)^2) * product B ((clock T-clock t)^2) := by
  have w : 0 < timeWeight.eval t := by rw [weight_eval]; positivity
  have u : (poly (plus (lag T) (weighted (2*c) sextic))).eval t =
      timeWeight.eval t*(clock T-clock t+(c:ℝ)/rate t) := by
    rw [poly_plus,lag_real,poly_weighted,sextic_formula,eval_add,lag_eval,
      eval_mul,eval_C,eval_pow,eval_add,eval_one,eval_pow,eval_X,weight_eval,rate]
    push_cast
    have v : 0 < 1+t^2 := by positivity
    field_simp
    ring
  rw [excessQ,poly_minus,poly_weighted,poly_weighted,block_real,block_real,thermal_real,
    thermal_real,lag_real,eval_sub,eval_mul,eval_mul,eval_C,eval_C,quartic_eval B (lag_eval T t),
    quartic_eval B u]
  push_cast
  rw [sub_pos,mul_left_comm (product _ 0),mul_left_comm (product _ (_^2)),
    mul_lt_mul_iff_of_pos_left (pow_pos w 4)]

theorem capacity_bound (h : 1 ≤ (B:ℝ)) (he : 0 ≤ η) (ht : t ∈ Icc 0 (T:ℝ)) :
    cost B T η t ≤ rate t * clock t := by
  have u := (gap_range h (clock_box T) he (clock_lag ht)).2
  rw [sub_sub_cancel] at u
  have v := ht.1
  exact mul_le_mul_of_nonneg_left u (by unfold rate; positivity)

/-- Cost exceeds a rational trial level exactly when the capacity
and entropy polynomials are simultaneously positive. The second
test needs the first to exclude saturated, out-of-range arguments. -/
theorem price_test (h : 1 ≤ (B:ℝ)) (he : 0 ≤ η) (eq : (m:ℝ) = gap B (clock T) η 0)
    (hc : 0 ≤ (c:ℝ)) (ht : t ∈ Icc 0 (T:ℝ)) :
    positiveAt (poly (capacityQ c)) (poly (excessQ B T m c)) t ↔ (c:ℝ) < cost B T η t := by
  rw [positiveAt,capacity_sign]
  by_cases u : (c:ℝ) < rate t * clock t
  · have z : 0 < t := ht.1.lt_of_ne (by
      intro k
      rw [← k,show rate 0 = 0 by norm_num [rate],zero_mul] at u
      exact not_lt.mpr hc u)
    have l := rate_pos z
    have x := (div_lt_iff₀' l).mpr u
    rw [and_iff_right u,excess_sign B T m c z,cost,← div_lt_iff₀' l]
    exact (exceeds_gap h (clock_box T) he eq (clock_lag ht)
      (div_nonneg hc l.le) (by linarith only [x])).symm
  exact iff_of_false (fun k => u k.1) (fun v => u (v.trans_le (capacity_bound h he ht)))

end Price

section Choice

variable {B T m c t : ℚ} {η : ℝ}

theorem beats_iff (h : 1 ≤ (B:ℝ)) (hT : 0 < (T:ℝ)) (he : 0 ≤ η)
    (eq : (m:ℝ) = gap B (clock T) η 0) (hc : 0 ≤ (c:ℝ)) :
    beats B T m c = true ↔ ∃ z ∈ Icc 0 (T:ℝ), (c:ℝ) < cost B T η z := by
  rw [beats,reachable_iff (first_inside hT),run,← first_peak h he]
  exact exists_congr fun z => and_congr_right fun hz => price_test h he eq hc
    (Icc_subset_Icc_left (Rat.cast_nonneg.mpr (first_nonneg T)) hz)

theorem beats_bound (h : 1 ≤ (B:ℝ)) (hT : 0 < (T:ℝ)) (he : 0 ≤ η)
    (eq : (m:ℝ) = gap B (clock T) η 0) (hc : 0 ≤ (c:ℝ)) :
    beats B T m c = false ↔ ∀ z ∈ Icc 0 (T:ℝ), cost B T η z ≤ (c:ℝ) := by
  rw [Bool.eq_false_iff,ne_eq,beats_iff h hT he eq hc]
  push_neg
  rfl

theorem winning_iff (hT : 0 < (T:ℝ)) :
    (∃ t, winningTime B T m c = some t) ↔ beats B T m c = true := by
  have w := first_inside hT
  rw [winningTime,witness_iff,beats,reachable_iff w,and_iff_right w]

theorem winning_sound (h : 1 ≤ (B:ℝ)) (he : 0 ≤ η)
    (eq : (m:ℝ) = gap B (clock T) η 0) (hc : 0 ≤ (c:ℝ))
    (e : winningTime B T m c = some t) :
    (t:ℝ) ∈ Ioc 0 (T:ℝ) ∧ (c:ℝ) < cost B T η t := by
  obtain ⟨hu,hp⟩ := witness_sound e
  have ht : (t:ℝ) ∈ Icc 0 (T:ℝ) := ⟨Rat.cast_nonneg.mpr ((first_nonneg T).trans hu.1),
    Rat.cast_le.mpr hu.2⟩
  have u := (price_test h he eq hc ht).mp hp
  refine ⟨⟨ht.1.lt_of_ne ?_,ht.2⟩,u⟩
  intro k
  rw [← k,cost,show rate 0 = 0 by norm_num [rate],zero_mul] at u
  exact (not_lt.mpr hc) u

def endpointQ (T m : ℚ) := rateQ T * m

theorem endpoint_cost (eq : (m:ℝ) = gap B (clock T) η 0) :
    (endpointQ T m:ℝ) = cost B T η T := by
  rw [endpointQ,Rat.cast_mul,rate_real,eq,endpoint]

theorem endpoint_nonneg (hT : 0 < (T:ℝ)) (hm : 0 ≤ (m:ℝ)) : 0 ≤ (endpointQ T m:ℝ) := by
  rw [endpointQ,Rat.cast_mul,rate_real]
  exact mul_nonneg (rate_pos hT).le hm

/-- For a valid rejection, return a rational time with strictly
larger cost. Invalid and accepted inputs both give no witness. -/
def counterTime (B T m : ℚ) : Option ℚ :=
  if terminal B T m = some false then winningTime B T m (endpointQ T m) else none

theorem rejected_valid (e : terminal B T m = some false) : valid B T m = true := by
  by_contra! v
  rw [terminal,if_neg v] at e
  contradiction

theorem counter_iff : (∃ t, counterTime B T m = some t) ↔ terminal B T m = some false := by
  rw [counterTime]
  split
  next e =>
    have hv := rejected_valid e
    obtain ⟨h,hT,hm⟩ := valid_real.mp hv
    obtain ⟨he,eq⟩ := canonical h (clock_box T) hm
    rw [winning_iff hT,beats_iff h hT he eq (endpoint_nonneg hT hm.1),
      endpoint_cost eq,terminal_negative hv]
  next e => simp [e]

theorem counter_measured (he : 0 ≤ η) (eq : (m:ℝ) = gap B (clock T) η 0)
    (e : counterTime B T m = some t) :
    (t:ℝ) ∈ Ioo 0 (T:ℝ) ∧ cost B T η T < cost B T η t := by
  have k := counter_iff.mp ⟨t,e⟩
  have hv := rejected_valid k
  obtain ⟨h,hT,hm⟩ := valid_real.mp hv
  rw [counterTime,if_pos k] at e
  obtain ⟨ht,u⟩ := winning_sound h he eq (endpoint_nonneg hT hm.1) e
  rw [endpoint_cost eq] at u
  exact ⟨⟨ht.1,ht.2.lt_of_ne (fun z => u.ne (by rw [z]))⟩,u⟩

theorem counter_exact (e : counterTime B T m = some t) :
    (t:ℝ) ∈ Ioo 0 (T:ℝ) ∧ cost B T (signal B m/2) T < cost B T (signal B m/2) t := by
  have k := counter_iff.mp ⟨t,e⟩
  have hv := rejected_valid k
  obtain ⟨h,_,hm⟩ := valid_real.mp hv
  obtain ⟨he,eq⟩ := canonical h (clock_box T) hm
  exact counter_measured he eq e

end Choice

section Ceiling
open Entropy

variable {B T m : ℚ} {η : ℝ}

/-- The absolute ceiling can only be attained at time one.
At that time the criterion is a rational test on thermal factors. -/
def fullPeak (B T m : ℚ) := decide (1 ≤ T ∧
  thermal B ((clockQ T)^2) * thermal B 0 ≤ thermal B (m^2) * thermal B ((clockQ T-clockQ 1)^2))

theorem capacity_ceiling {t : ℝ} (ht : 0 ≤ t) :
    rate t * clock t ≤ 1/64 ∧ (1/64 ≤ rate t * clock t → t = 1) := by
  have r : 0 < 1+t^2 := by positivity
  have e : rate t * clock t = (t/(1+t^2))^3/8 := by
    unfold rate clock
    field_simp
    ring
  have w : t/(1+t^2) ≤ 1/2 := by
    rw [div_le_div_iff₀ r (by norm_num)]
    linarith only [sq_nonneg (t-1)]
  have a : 0 ≤ t/(1+t^2) := by positivity
  rw [e]
  refine ⟨by linarith only [pow_le_pow_left₀ a w 3],fun h => ?_⟩
  have b : 1/2 ≤ t/(1+t^2) := by
    by_contra! u
    linarith only [h,pow_lt_pow_left₀ u a (by decide : (3:ℕ) ≠ 0)]
  rw [div_le_div_iff₀ (by norm_num) r] at b
  nlinarith only [b]

theorem saturated_reading {B R d m η : ℝ} (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4))
    (he : 0 ≤ η) (eq : m = gap B R η 0) (hd : d ∈ Icc 0 R) :
    product B (R^2) * product B 0 ≤ product B (m^2) * product B (d^2) ↔
      gap B R η d = R-d := by
  have p := one_pos.trans_le h
  have hg := gap_range h hr he (d:=0) ⟨le_rfl,hr.1⟩
  rw [← eq,sub_zero] at hg
  have a := product_pos p (square (Icc_subset_Icc_right hr.2 hg))
  have b := product_pos p (u:=0) ⟨le_rfl,by norm_num⟩
  have md := Icc_subset_Icc_right hr.2 hd
  have c := product_pos p (square md)
  have w := product_pos p (square hr)
  have v := (increasing h).monotoneOn ⟨le_rfl,by norm_num⟩ md md.1
  rw [signal_zero h] at v
  have f : signal B m = min (signal B R) (2*η) := eq.symm ▸ clipped_signal h hr he
  have cut : signal B R - signal B d ≤ signal B m ↔
      signal B R - signal B d ≤ 2*η := by rw [f,le_min_iff,and_iff_right (sub_le_self _ v)]
  rw [ceiling h hr he hd,← cut]
  unfold signal
  rw [rise_diff p (square md) (square hr),rise,
    Real.log_le_log_iff (div_pos w c) (div_pos a b),div_le_div_iff₀ c b]

theorem full_peak_iff (h : 1 ≤ (B:ℝ)) (he : 0 ≤ η) (eq : (m:ℝ) = gap B (clock T) η 0) :
    fullPeak B T m = true ↔ 1 ≤ (T:ℝ) ∧ cost B T η 1 = 1/64 := by
  rw [fullPeak,decide_eq_true_eq,← Rat.cast_le (K:=ℝ),Rat.cast_one]
  refine and_congr_right fun hT => ?_
  rw [← Rat.cast_le (K:=ℝ),Rat.cast_mul,Rat.cast_mul,thermal_real,thermal_real,thermal_real,
    thermal_real,Rat.cast_zero,Rat.cast_pow,Rat.cast_pow,Rat.cast_pow,Rat.cast_sub,
    clock_real,clock_real,Rat.cast_one,saturated_reading h (clock_box T) he eq
      (clock_lag (t:=1) ⟨zero_le_one,hT⟩),sub_sub_cancel,cost,
    show rate 1 = 1/8 by norm_num [rate]]
  rw [show clock 1 = 1/8 by norm_num [clock]]
  constructor <;> intro u <;> linarith only [u]

theorem global_ceiling (h : 1 ≤ (B:ℝ)) (he : 0 ≤ η) {t : ℝ} (ht : t ∈ Icc 0 (T:ℝ)) :
    cost B T η t ≤ 1/64 :=
  (capacity_bound h he ht).trans (capacity_ceiling ht.1).1

theorem full_peak_exact (h : 1 ≤ (B:ℝ)) (he : 0 ≤ η) (eq : (m:ℝ) = gap B (clock T) η 0) :
    fullPeak B T m = true ↔ ∃ t ∈ Icc 0 (T:ℝ), cost B T η t = 1/64 := by
  rw [full_peak_iff h he eq]
  refine ⟨fun u => ⟨1,⟨zero_le_one,u.1⟩,u.2⟩,?_⟩
  rintro ⟨t,ht,u⟩
  have v := (capacity_ceiling ht.1).2 (u.ge.trans (capacity_bound h he ht))
  subst t
  exact ⟨ht.2,u⟩

end Ceiling

section Optimization

variable {B T m : ℚ} {η : ℝ} {n : ℕ} {p : ℚ × ℚ}

theorem small_cost (h : 1 ≤ (B:ℝ)) (he : 0 ≤ η) (eq : (m:ℝ) = gap B (clock T) η 0)
    {t : ℝ} (ht : t ∈ Icc 0 (T:ℝ)) : cost B T η t ≤ (m:ℝ)/4 := by
  have a := clock_lag ht
  have g := gap_anti h (clock_box T) he ⟨le_rfl,(clock_box T).1⟩ a a.1
  rw [← eq] at g
  have v : rate t ≤ 1/4 := by
    rw [rate,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [sq_nonneg (t-1),sq_nonneg t,sq_nonneg (t^2)]
  rw [cost,div_eq_mul_one_div,mul_comm (m:ℝ)]
  exact mul_le_mul v g (gap_range h (clock_box T) he a).1 (by norm_num)

def searchLevels (m e : ℚ) := (⌊m/(2*e)⌋₊ + 1).log2

theorem search_error (m : ℚ) {e : ℚ} (he : 0 < e) :
    (m/4)/2^(searchLevels m e) < e := by
  have u : m/(2*e) < (2:ℚ)^(searchLevels m e + 1) := by
    apply lt_trans (Nat.lt_floor_add_one _)
    unfold searchLevels
    exact_mod_cast (Nat.lt_log2_self (n:=⌊m/(2*e)⌋₊ + 1))
  rw [div_lt_iff₀ (by positivity),pow_succ] at u
  rw [div_lt_iff₀ (by positivity)]
  linarith only [u]

def priceStep (B T m : ℚ) (p : ℚ × ℚ) :=
  let a := (p.1+p.2)/2
  if beats B T m a then (a,p.2) else (p.1,a)

def window (B T m : ℚ) : ℕ → ℚ × ℚ
  | 0 => (endpointQ T m,m/4)
  | n+1 => priceStep B T m (window B T m n)

structure Window (B T m : ℚ) (η : ℝ) (n : ℕ) (p : ℚ × ℚ) : Prop where
  base : endpointQ T m ≤ p.1
  lower : 0 ≤ p.1
  possible : beats B T m p.1 = true
  upper : ∀ z ∈ Icc 0 (T:ℝ), cost B T η z ≤ (p.2:ℝ)
  width : p.2-p.1 ≤ (m/4)/2^n

theorem window_start (he : 0 ≤ η) (eq : (m:ℝ) = gap B (clock T) η 0)
    (e : terminal B T m = some false) : Window B T m η 0 (window B T m 0) := by
  obtain ⟨h,hT,hm⟩ := valid_real.mp (rejected_valid e)
  have r := endpoint_nonneg hT hm.1
  have a := Rat.cast_nonneg.mp r
  have w := mt (measured h hT he eq).mpr (by simp [e])
  push_neg at w
  have k := (beats_iff h hT he eq r).mpr (by rw [endpoint_cost eq]; exact w)
  refine ⟨le_rfl,a,k,fun z hz => ?_,?_⟩
  · simp only [window,Rat.cast_div,Rat.cast_ofNat]
    exact small_cost h he eq hz
  simp only [window,pow_zero,div_one]
  exact sub_le_self _ a

theorem window_step (h : 1 ≤ (B:ℝ)) (hT : 0 < (T:ℝ)) (he : 0 ≤ η)
    (eq : (m:ℝ) = gap B (clock T) η 0) (w : Window B T m η n p) :
    Window B T m η (n+1) (priceStep B T m p) := by
  obtain ⟨t,ht,u⟩ := (beats_iff h hT he eq (Rat.cast_nonneg.mpr w.lower)).mp w.possible
  have l : p.1 < p.2 := Rat.cast_lt.mp (u.trans_le (w.upper _ ht))
  have k : p.1 ≤ (p.1+p.2)/2 := by linarith only [l]
  have a := w.lower.trans k
  have v : (p.2-p.1)/2 ≤ (m/4)/2^(n+1) := by
    rw [pow_succ,← div_div]
    exact div_le_div_of_nonneg_right w.width (by norm_num)
  simp only [priceStep]
  split
  next g =>
    exact ⟨w.base.trans k,a,g,w.upper,by dsimp only; linarith only [v]⟩
  next g =>
    have b := (beats_bound h hT he eq (Rat.cast_nonneg.mpr a)).mp (Bool.eq_false_iff.mpr g)
    exact ⟨w.base,w.lower,w.possible,b,by dsimp only; linarith only [v]⟩

theorem window_correct (he : 0 ≤ η) (eq : (m:ℝ) = gap B (clock T) η 0)
    (e : terminal B T m = some false) (n : ℕ) : Window B T m η n (window B T m n) := by
  obtain ⟨h,hT,_⟩ := valid_real.mp (rejected_valid e)
  induction n with
  | zero => exact window_start he eq e
  | succ n ih => exact window_step h hT he eq ih

end Optimization

section Peak

variable {B T m e : ℚ} {η : ℝ}

structure Peak where
  time : ℚ
  low : ℚ
  high : ℚ
  deriving Repr

/-- Find a rational evaluation time and bound its global cost loss by e.
If the right endpoint is optimal, return its exact cost immediately. -/
def maximize (B T m e : ℚ) : Option Peak :=
  if 0 < e then
    match terminal B T m with
    | none => none
    | some true => some ⟨T,endpointQ T m,endpointQ T m⟩
    | some false =>
      if fullPeak B T m then some ⟨1,1/64,1/64⟩
      else
        let p := window B T m (searchLevels m e)
        (winningTime B T m p.1).map fun t => ⟨t,p.1,p.2⟩
  else none

structure PeakBound (B T : ℚ) (η : ℝ) (e : ℚ) (a : Peak) : Prop where
  time : (a.time:ℝ) ∈ Ioc 0 (T:ℝ)
  base : cost B T η T ≤ (a.low:ℝ)
  lower : (a.low:ℝ) ≤ cost B T η a.time
  upper : ∀ z ∈ Icc 0 (T:ℝ), cost B T η z ≤ (a.high:ℝ)
  width : a.high - a.low < e
  sharp : a.time = T ∨ cost B T η T < cost B T η a.time

theorem max_available :
    (∃ a, maximize B T m e = some a) ↔ valid B T m = true ∧ 0 < e := by
  rw [maximize]
  split
  next h =>
    rw [and_iff_left h]
    cases k : terminal B T m with
    | none => simp [(no_answer.1.mp k)]
    | some v =>
      have hv : valid B T m = true := by
        by_contra! u
        rw [terminal,if_neg u] at k
        contradiction
      cases v with
      | true => simp [hv]
      | false =>
        obtain ⟨hB,hT,hm⟩ := valid_real.mp hv
        obtain ⟨he,eq⟩ := canonical hB (clock_box T) hm
        have w := window_correct he eq k (searchLevels m e)
        obtain ⟨t,ht⟩ := (winning_iff hT).mpr w.possible
        cases g : fullPeak B T m <;> simp [hv,ht,g]
  next h => simp [h]

theorem max_measured (he : 0 ≤ η) (eq : (m:ℝ) = gap B (clock T) η 0)
    {a : Peak} (out : maximize B T m e = some a) : PeakBound B T η e a := by
  obtain ⟨v,pe⟩ := max_available.mp ⟨a,out⟩
  obtain ⟨h,hT,_⟩ := valid_real.mp v
  rw [maximize,if_pos pe] at out
  cases k : terminal B T m with
  | none => simp [k] at out
  | some b =>
    cases b with
    | true =>
      simp only [k,Option.some.injEq] at out
      rw [← out]
      have u := endpoint_cost eq
      refine ⟨⟨hT,le_rfl⟩,u.ge,u.le,fun z hz => ?_,by simp [pe],.inl rfl⟩
      exact ((measured h hT he eq).mp k z hz).trans_eq u.symm
    | false =>
      by_cases v : fullPeak B T m = true
      · obtain ⟨l,u⟩ := (full_peak_iff h he eq).mp v
        have j : cost B T η T < cost B T η 1 := by
          by_contra! g
          have z := (measured h hT he eq).mpr fun _ hz =>
            (global_ceiling h he hz).trans (u.ge.trans g)
          simp [k] at z
        simp only [k,v,if_true,Option.some.injEq] at out
        rw [← out]
        refine ⟨by simpa using l,?_,?_,fun z hz => ?_,by simp [pe],?_⟩
        · simpa using (j.trans_eq u).le
        · simpa using u.ge
        · simpa using global_ceiling h he hz
        exact .inr (by simpa using j)
      have w := window_correct he eq k (searchLevels m e)
      obtain ⟨t,ht⟩ := (winning_iff hT).mpr w.possible
      obtain ⟨mT,u⟩ := winning_sound h he eq (Rat.cast_nonneg.mpr w.lower) ht
      have g := (Rat.cast_le (K:=ℝ)).mpr w.base
      rw [endpoint_cost eq] at g
      simp only [k,v,if_false,ht] at out
      rw [← Option.some.inj out]
      exact ⟨mT,g,u.le,w.upper,w.width.trans_lt (search_error m pe),.inr (g.trans_lt u)⟩

theorem max_exact {a : Peak} (out : maximize B T m e = some a) :
    PeakBound B T (signal B m/2) e a := by
  obtain ⟨v,_⟩ := max_available.mp ⟨a,out⟩
  obtain ⟨h,_,hm⟩ := valid_real.mp v
  obtain ⟨he,eq⟩ := canonical h (clock_box T) hm
  exact max_measured he eq out

theorem max_error {a : Peak} (u : PeakBound B T η e a) :
    ∀ z ∈ Icc 0 (T:ℝ), cost B T η z - cost B T η a.time < e := by
  intro z hz
  have k : (a.high:ℝ) - a.low < e := by exact_mod_cast u.width
  exact (sub_le_sub (u.upper z hz) u.lower).trans_lt k

end Peak

end Kasumi.Onset.Power.Decision

#print axioms Kasumi.Onset.Power.Decision.clipped_signal
#print axioms Kasumi.Onset.Power.Decision.canonical
#print axioms Kasumi.Onset.Power.Decision.exceeds_gap
#print axioms Kasumi.Onset.Power.Decision.first_nonneg
#print axioms Kasumi.Onset.Power.Decision.first_inside
#print axioms Kasumi.Onset.Power.Decision.first_peak
#print axioms Kasumi.Onset.Power.Decision.sextic_formula
#print axioms Kasumi.Onset.Power.Decision.capacity_sign
#print axioms Kasumi.Onset.Power.Decision.excess_sign
#print axioms Kasumi.Onset.Power.Decision.capacity_bound
#print axioms Kasumi.Onset.Power.Decision.price_test
#print axioms Kasumi.Onset.Power.Decision.beats_iff
#print axioms Kasumi.Onset.Power.Decision.beats_bound
#print axioms Kasumi.Onset.Power.Decision.winning_iff
#print axioms Kasumi.Onset.Power.Decision.winning_sound
#print axioms Kasumi.Onset.Power.Decision.endpoint_cost
#print axioms Kasumi.Onset.Power.Decision.endpoint_nonneg
#print axioms Kasumi.Onset.Power.Decision.rejected_valid
#print axioms Kasumi.Onset.Power.Decision.counter_iff
#print axioms Kasumi.Onset.Power.Decision.counter_measured
#print axioms Kasumi.Onset.Power.Decision.counter_exact
#print axioms Kasumi.Onset.Power.Decision.capacity_ceiling
#print axioms Kasumi.Onset.Power.Decision.saturated_reading
#print axioms Kasumi.Onset.Power.Decision.full_peak_iff
#print axioms Kasumi.Onset.Power.Decision.global_ceiling
#print axioms Kasumi.Onset.Power.Decision.full_peak_exact
#print axioms Kasumi.Onset.Power.Decision.small_cost
#print axioms Kasumi.Onset.Power.Decision.search_error
#print axioms Kasumi.Onset.Power.Decision.window_start
#print axioms Kasumi.Onset.Power.Decision.window_step
#print axioms Kasumi.Onset.Power.Decision.window_correct
#print axioms Kasumi.Onset.Power.Decision.max_available
#print axioms Kasumi.Onset.Power.Decision.max_measured
#print axioms Kasumi.Onset.Power.Decision.max_exact
#print axioms Kasumi.Onset.Power.Decision.max_error
