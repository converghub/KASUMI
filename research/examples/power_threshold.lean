import power_late
import Mathlib.Algebra.Polynomial.Roots

/-! The exact threshold for a terminal maximum at every positive horizon.

Beyond the turn, the local condition bounds the terminal amplitude
by 1/16, exactly the clock at the maximum of the rate. The earlier
times can be discarded. This removes the saturation on the remaining
interval. A cubic strictly decreases with the terminal amplitude
at every strictly earlier time. Clearing denominators in time gives
one polynomial of degree at most 24.

Theorems all_times and noise_iff describe the single noise interval.
Theorems finite_iff and cutoff_certificate reduce both the decision and
the identification of its threshold to finite tests over the reals.
These statements do not implement isolation of the real roots.
A reduced threshold forces an earlier tie at the threshold itself.
Below it the terminal maximizer is unique for positive noise. -/

noncomputable section
namespace Kasumi.Onset.Power
open Entropy Set Filter
open scoped Topology

variable {B R η d a m n t T : ℝ}

section Branch

/-- Start of the decreasing part of the rate. The clock there is
exactly the largest possible local critical gap beyond the turn. -/
def crest := Real.sqrt (1/3)

theorem crest_sq : crest^2 = 1/3 := Real.sq_sqrt (by norm_num)

theorem crest_pos : 0 < crest := Real.sqrt_pos.mpr (by norm_num)

theorem crest_small : crest < 1 := by
  nlinarith only [crest_sq]

theorem crest_clock : clock crest = 1/16 := by
  rw [clock,crest_sq]
  norm_num

theorem rate_up : StrictMonoOn rate (Icc 0 crest) := by
  have c : Continuous rate :=
    continuous_iff_continuousAt.mpr fun x => (rate_derivative x).continuousAt
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) c.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(rate_derivative x).deriv]
  have q := pow_lt_pow_left₀ hx.2 hx.1.le (by decide : (2:ℕ) ≠ 0)
  rw [crest_sq] at q
  exact div_pos (by linarith only [q]) (by positivity)

theorem rate_down : StrictAntiOn rate (Ici crest) := by
  have c : Continuous rate :=
    continuous_iff_continuousAt.mpr fun x => (rate_derivative x).continuousAt
  refine strictAntiOn_of_deriv_neg (convex_Ici _) c.continuousOn ?_
  intro x hx
  rw [interior_Ici] at hx
  rw [(rate_derivative x).deriv]
  have q := pow_lt_pow_left₀ (mem_Ioi.mp hx) crest_pos.le (by decide : (2:ℕ) ≠ 0)
  rw [crest_sq] at q
  exact div_neg_of_neg_of_pos (by linarith only [q]) (by positivity)

theorem before_crest (h : 1 ≤ B) (he : 0 ≤ η) (hc : crest ≤ T)
    (ht : t ∈ Icc 0 crest) : cost B T η t ≤ cost B T η crest := by
  let hs : crest ∈ Icc 0 T := ⟨crest_pos.le,hc⟩
  let hy : t ∈ Icc 0 T := ⟨ht.1,ht.2.trans hc⟩
  exact mul_le_mul (rate_up.monotoneOn ht ⟨crest_pos.le,le_rfl⟩ ht.2)
    (gap_anti h (clock_box T) he (clock_lag hs) (clock_lag hy)
      (sub_le_sub_left (clock_strict.monotoneOn ht.1 crest_pos.le ht.2) _))
    (gap_range h (clock_box T) he (clock_lag hy)).1 (rate_pos crest_pos).le

theorem after_crest (h : 1 ≤ B) (he : 0 ≤ η) (hc : crest ≤ T) :
    (∀ t ∈ Icc 0 T, cost B T η t ≤ cost B T η T) ↔
      ∀ t ∈ Icc crest T, cost B T η t ≤ cost B T η T := by
  refine ⟨fun f t ht => f t ⟨crest_pos.le.trans ht.1,ht.2⟩,fun f t ht => ?_⟩
  rcases le_total crest t with u | u
  · exact f t ⟨u,ht.2⟩
  exact (before_crest h he hc ⟨ht.1,u⟩).trans (f crest ⟨le_rfl,hc⟩)

theorem critical_small (ht : turn < T) : critical T < 1/16 := by
  have hl := unit_le_turn.trans_lt ht
  have t : 0 < 1+T^2 := by positivity
  have u : 0 < 3*T^2-1 := by nlinarith only [hl]
  have k : turn^2 < T^2 := pow_lt_pow_left₀ ht turn_pos.le (by decide)
  have g : 6 < 3*(T^2+turn^2) := by
    have p := turn_square
    have q : 0 < Real.sqrt 3 := by positivity
    linarith only [k,p,q]
  have o : 0 < (T^2-turn^2)*(3*(T^2+turn^2)-6) :=
    mul_pos (sub_pos.mpr k) (sub_pos.mpr g)
  have l : 1+6*turn^2-3*(turn^2)^2 = 0 := by
    rw [turn_square]
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [critical_formula hl,clock,div_lt_iff₀ u,← mul_div_assoc,div_lt_iff₀ t]
  linarith only [l,o]

def scale (T t : ℝ) := rate T / rate t

theorem scale_range (ht : t ∈ Icc crest T) : scale T t ∈ Ioc (0:ℝ) 1 := by
  have p := rate_pos (crest_pos.trans_le ht.1)
  exact ⟨div_pos (rate_pos ((crest_pos.trans_le ht.1).trans_le ht.2)) p,
    (div_le_one p).mpr (rate_down.antitoneOn ht.1 (ht.1.trans ht.2) ht.2)⟩

theorem room (hu : turn < T) (ht : t ∈ Icc crest T)
    (hm : m ∈ Icc 0 (critical T)) :
    clock T-clock t+scale T t*m < clock T := by
  have e := mul_le_of_le_one_left hm.1 (scale_range ht).2
  have b := clock_strict.monotoneOn crest_pos.le (crest_pos.le.trans ht.1) ht.1
  linarith only [crest_clock,b,e,hm.2,critical_small hu]

end Branch

section Cubic

def chord (u x : ℝ) := x*(1-u*x^2)

def increment (x : ℝ) := x^2*(1-x^2)

/-- Cubic after cancelling the common factor m. The value at zero
is retained so that the admissible amplitudes form a closed set. -/
def margin (B d a m : ℝ) :=
  B*(B+1)*(2*d*a*(1-2*d^2) - 6*d^2*a^2*m - 4*d*a^3*m^2 -
    (1-a^2)*chord (1+a^2) m) - increment d*chord 1 m

theorem cubic_identity (B d a m : ℝ) :
    product B ((d+a*m)^2)*product B 0 - product B (d^2)*product B (m^2) =
      m * margin B d a m := by
  unfold product margin chord increment
  ring

theorem chord_up {u : ℝ} (hu : u ≤ 2) : StrictMonoOn (chord u) (Icc (0:ℝ) (1/4)) := by
  intro x hx y hy k
  have s : x^2 + x*y + y^2 ≤ 3/16 := by
    linarith only [pow_le_pow_left₀ hx.1 hx.2 2, pow_le_pow_left₀ hy.1 hy.2 2,
      mul_le_mul hx.2 hy.2 hy.1 (by norm_num)]
  have j : 0 ≤ x^2 + x*y + y^2 :=
    add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hx.1 hy.1)) (sq_nonneg _)
  have b : u * (x^2+x*y+y^2) < 1 := by
    linarith only [mul_le_mul_of_nonneg_right hu j,s]
  rw [← sub_pos,show chord u y - chord u x =
    (y-x)*(1-u*(x^2+x*y+y^2)) by unfold chord;ring]
  exact mul_pos (sub_pos.mpr k) (sub_pos.mpr b)

theorem increment_bound_pos (hd : d ∈ Icc (0:ℝ) (1/4)) : 0 ≤ increment d :=
  mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ((pow_le_pow_left₀ hd.1 hd.2 2).trans (by norm_num)))

theorem term_anti (hd : 0 ≤ d) (ha : a ∈ Icc (0:ℝ) 1)
    (hm : m ∈ Icc (0:ℝ) (1/4)) (hn : n ∈ Icc (0:ℝ) (1/4)) (hmn : m ≤ n) :
    2*d*a*(1-2*d^2) - 6*d^2*a^2*n - 4*d*a^3*n^2 - (1-a^2)*chord (1+a^2) n ≤
    2*d*a*(1-2*d^2) - 6*d^2*a^2*m - 4*d*a^3*m^2 - (1-a^2)*chord (1+a^2) m := by
  have t : a^2 ≤ 1 := (pow_le_pow_left₀ ha.1 ha.2 2).trans (by norm_num)
  have p := ha.1
  exact sub_le_sub (sub_le_sub (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hmn (by positivity)))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.1 hmn 2) (by positivity)))
    (mul_le_mul_of_nonneg_left
      ((chord_up (by linarith only [t] : 1+a^2 ≤ 2)).monotoneOn hm hn hmn)
      (sub_nonneg.mpr t))

theorem margin_anti (h : 1 ≤ B) (hd : d ∈ Icc (0:ℝ) (1/4)) (ha : a ∈ Icc (0:ℝ) 1) :
    AntitoneOn (margin B d a) (Icc (0:ℝ) (1/4)) := by
  intro m hm n hn e
  have p := one_pos.trans_le h
  exact sub_le_sub (mul_le_mul_of_nonneg_left (term_anti hd.1 ha hm hn e) (by positivity))
    (mul_le_mul_of_nonneg_left ((chord_up (by norm_num : (1:ℝ) ≤ 2)).monotoneOn hm hn e)
      (increment_bound_pos hd))

theorem margin_strict (h : 1 ≤ B) (hd : d ∈ Ioc (0:ℝ) (1/4)) (ha : a ∈ Icc (0:ℝ) 1) :
    StrictAntiOn (margin B d a) (Icc (0:ℝ) (1/4)) := by
  intro m hm n hn e
  have p := one_pos.trans_le h
  have g : 0 < increment d := mul_pos (pow_pos hd.1 2)
    (sub_pos.mpr ((pow_le_pow_left₀ hd.1.le hd.2 2).trans_lt (by norm_num)))
  have q := mul_le_mul_of_nonneg_left (term_anti hd.1.le ha hm hn e.le)
    (show 0 ≤ B*(B+1) by positivity)
  have r := mul_lt_mul_of_pos_left (chord_up (by norm_num : (1:ℝ) ≤ 2) hm hn e) g
  unfold margin
  linarith only [q,r]

theorem margin_start (h : 1 ≤ B) (hd : d ∈ Icc (0:ℝ) (1/4)) (ha : 0 ≤ a) :
    0 ≤ margin B d a 0 := by
  have v : 0 ≤ 1-2*d^2 := by linarith only [pow_le_pow_left₀ hd.1 hd.2 2]
  have p := one_pos.trans_le h
  have l := hd.1
  simp only [margin,chord,zero_mul,sub_zero,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  positivity

theorem margin_cont (B d a : ℝ) : Continuous (margin B d a) := by
  unfold margin chord
  fun_prop

end Cubic

section Reduction

theorem entropy_bound (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4))
    (he : 0 ≤ η) (hd : d ∈ Icc 0 R) {x : ℝ} (hx : 0 ≤ x) (hroom : d+x < R) :
    gap B R η d ≤ x ↔ 2*η ≤ signal B (d+x) - signal B d := by
  obtain ⟨g,u⟩ := high_reading h hr he hd
  have a : Real.sqrt (high B R η d) ∈ Icc (0:ℝ) (1/4) :=
    ⟨Real.sqrt_nonneg _, ((Real.sqrt_le_sqrt g.2).trans_eq (Real.sqrt_sq hr.1)).trans hr.2⟩
  have b : d+x ∈ Icc (0:ℝ) (1/4) := ⟨add_nonneg hd.1 hx,hroom.le.trans hr.2⟩
  have e : signal B (Real.sqrt (high B R η d)) =
      min (signal B R) (signal B d + 2*η) := by
    rw [signal,Real.sq_sqrt ((sq_nonneg _).trans g.1),u]
    rfl
  rw [gap,sub_le_iff_le_add',← (increasing h).le_iff_le a b,e,min_le_iff,
    or_iff_right (not_le.mpr (increasing h b hr hroom)),le_sub_iff_add_le']

theorem endpoint_eq (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4))
    (he : 0 ≤ η) (hm : gap B R η 0 < R) :
    signal B (gap B R η 0) = 2*η := by
  have hg := (gap_range h hr he (d:=0) ⟨le_rfl,hr.1⟩).1
  have k := (gap_le_iff h hr he ⟨le_rfl,hr.1⟩ hg).mp le_rfl
  have j := k.2
  rw [zero_add,show rise B ((0:ℝ)^2) = 0 from signal_zero h,sub_zero] at j
  exact le_antisymm j ((endpoint_le h hr he ⟨hg,hm⟩).mp le_rfl)

theorem entropy_cubic (h : 1 ≤ B) (hd : d ∈ Icc (0:ℝ) (1/4))
    (hm : m ∈ Icc (0:ℝ) (1/4)) (hp : d+a*m ∈ Icc (0:ℝ) (1/4)) :
    signal B m ≤ signal B (d+a*m) - signal B d ↔ 0 ≤ m * margin B d a m := by
  have p := one_pos.trans_le h
  have pm := product_pos p (square hm)
  have pq := product_pos p (square hp)
  have pd := product_pos p (square hd)
  have po := product_pos p (u:=0) ⟨le_rfl,by norm_num⟩
  unfold signal
  rw [rise_diff p (square hd) (square hp),rise,
    Real.log_le_log_iff (div_pos pm po) (div_pos pq pd),div_le_div_iff₀ po pd,
    ← cubic_identity,sub_nonneg,mul_comm (product B (m^2))]

theorem checked_gap (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4)) (he : 0 ≤ η)
    (hd : d ∈ Icc 0 R) (ha : 0 ≤ a) (hm : m ∈ Ico 0 R)
    (eq : m = gap B R η 0) (r : d+a*m < R) :
    gap B R η d ≤ a*m ↔ 0 ≤ margin B d a m := by
  have g : d ∈ Icc (0:ℝ) (1/4) := Icc_subset_Icc_right hr.2 hd
  have k := mul_nonneg ha hm.1
  have u : signal B m = 2*η := by
    rw [eq]
    exact endpoint_eq h hr he (eq.symm.trans_lt hm.2)
  rw [entropy_bound h hr he hd k r,← u,entropy_cubic h g ⟨hm.1,hm.2.le.trans hr.2⟩
    ⟨add_nonneg hd.1 k,r.le.trans hr.2⟩]
  rcases hm.1.eq_or_lt with e|e
  · rw [← e,zero_mul]
    exact iff_of_true le_rfl (margin_start h g ha)
  exact mul_nonneg_iff_of_pos_left e

theorem checked_cost (h : 1 ≤ B) (hu : turn < T) (he : 0 ≤ η)
    (hm : m ∈ Icc 0 (critical T)) (eq : m = gap B (clock T) η 0)
    (ht : t ∈ Icc crest T) :
    cost B T η t ≤ cost B T η T ↔ 0 ≤ margin B (clock T-clock t) (scale T t) m := by
  have hₜ : 0 < t := crest_pos.trans_le ht.1
  have p := rate_pos hₜ
  have u : m < clock T := hm.2.trans_lt (critical_range (unit_le_turn.trans_lt hu)).2
  rw [endpoint,cost,← eq,← le_div_iff₀' p,mul_div_right_comm]
  exact checked_gap h (clock_box T) he (clock_lag ⟨hₜ.le,ht.2⟩)
    (scale_range ht).1.le ⟨hm.1,u⟩ eq (room hu ht hm)

theorem amplitude_rule (h : 1 ≤ B) (hl : 1 < T) (he : 0 ≤ η) :
    (∀ t ∈ Icc 0 T, cost B T η t ≤ cost B T η T) ↔
      gap B (clock T) η 0 ≤ critical T ∧
      (turn < T → ∀ t ∈ Icc crest T,
        0 ≤ margin B (clock T-clock t) (scale T t) (gap B (clock T) η 0)) := by
  have hT := zero_lt_one.trans hl
  have hw := crest_small.le.trans hl.le
  let m := gap B (clock T) η 0
  have pm : 0 ≤ m := (gap_range h (clock_box T) he ⟨le_rfl,(clock_pos hT).le⟩).1
  constructor
  · intro w
    have p : m ≤ critical T := (le_div_iff₀' (decline_pos hl)).mpr (necessary h hT he w)
    exact ⟨p,fun hu t ht =>
      (checked_cost h hu he ⟨pm,p⟩ rfl ht).mp ((after_crest h he hw).mp w t ht)⟩
  rintro ⟨e,g⟩
  rcases le_or_gt T turn with hu|hu
  · exact (peak_iff h hT hu he).mpr ((le_div_iff₀' (decline_pos hl)).mp e)
  exact (after_crest h he hw).mpr
    (fun t ht => (checked_cost h hu he ⟨pm,e⟩ rfl ht).mpr (g hu t ht))

end Reduction

section Limit

/-- Acceptable endpoint amplitudes, with zero included. -/
def allowed (B T : ℝ) :=
  Icc 0 (critical T) ∩ {m : ℝ | turn < T → ∀ t ∈ Icc crest T,
    0 ≤ margin B (clock T-clock t) (scale T t) m}

def cutoff (B T : ℝ) := sSup (allowed B T)

def noiseLimit (B T : ℝ) := signal B (cutoff B T)/2

theorem zero_allowed (h : 1 ≤ B) (hl : 1 < T) : 0 ∈ allowed B T := by
  refine ⟨⟨le_rfl,(critical_range hl).1.le⟩,fun _ t ht => ?_⟩
  exact margin_start h
    (Icc_subset_Icc_right (clock_box T).2 (clock_lag ⟨crest_pos.le.trans ht.1,ht.2⟩))
    (scale_range ht).1.le

theorem compact_allowed (B T : ℝ) : IsCompact (allowed B T) := by
  unfold allowed
  apply isCompact_Icc.inter_right
  simp_rw [setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le continuous_const (margin_cont _ _ _)

theorem greatest (h : 1 ≤ B) (hl : 1 < T) : IsGreatest (allowed B T) (cutoff B T) :=
  (compact_allowed B T).isGreatest_sSup ⟨0,zero_allowed h hl⟩

theorem cutoff_bounds (h : 1 ≤ B) (hl : 1 < T) :
    cutoff B T ∈ Icc 0 (critical T) := (greatest h hl).1.1

theorem cutoff_range (h : 1 ≤ B) (hl : 1 < T) :
    cutoff B T ∈ Ico 0 (clock T) :=
  ⟨(cutoff_bounds h hl).1,(cutoff_bounds h hl).2.trans_lt (critical_range hl).2⟩

theorem allowed_iff (h : 1 ≤ B) (hl : 1 < T) (hm : 0 ≤ m) :
    m ∈ allowed B T ↔ m ≤ cutoff B T := by
  have cv := greatest h hl
  refine ⟨fun a => cv.2 a,fun e => ⟨⟨hm,e.trans cv.1.1.2⟩,?_⟩⟩
  intro hu t ht
  have hₜ := crest_pos.le.trans ht.1
  have tr := (cutoff_range h hl).2.le.trans (clock_box T).2
  have v := margin_anti h
    (Icc_subset_Icc_right (clock_box T).2 (clock_lag ⟨hₜ,ht.2⟩))
    (show scale T t ∈ Icc (0:ℝ) 1 from ⟨(scale_range ht).1.le,(scale_range ht).2⟩)
  exact (cv.1.2 hu t ht).trans (v ⟨hm,e.trans tr⟩ ⟨cv.1.1.1,tr⟩ e)

theorem amplitude_iff (h : 1 ≤ B) (hl : 1 < T) (he : 0 ≤ η) :
    (∀ t ∈ Icc 0 T, cost B T η t ≤ cost B T η T) ↔ gap B (clock T) η 0 ≤ cutoff B T := by
  have g := (gap_range h (clock_box T) he ⟨le_rfl,(clock_box T).1⟩).1
  rw [← allowed_iff h hl g,amplitude_rule h hl he]
  exact ⟨fun x => ⟨⟨g,x.1⟩,x.2⟩,fun x => ⟨x.1.2,x.2⟩⟩

/-- For every horizon exceeding one, the admissible noise interval
has a single closed right endpoint. The saturation of an early
measurement cannot create a second interval. -/
theorem noise_iff (h : 1 ≤ B) (hl : 1 < T) (he : 0 ≤ η) :
    (∀ t ∈ Icc 0 T, cost B T η t ≤ cost B T η T) ↔ η ≤ noiseLimit B T := by
  rw [amplitude_iff h hl he,endpoint_le h (clock_box T) he (cutoff_range h hl),noiseLimit,
    le_div_iff₀' (by norm_num : (0:ℝ)<2)]

theorem all_times (h : 1 ≤ B) (hT : 0 < T) (he : 0 ≤ η) :
    (∀ t ∈ Icc 0 T, cost B T η t ≤ cost B T η T) ↔ T ≤ 1 ∨ η ≤ noiseLimit B T := by
  rcases le_or_gt T 1 with hu|hu
  · exact iff_of_true (fun _ ht => early h hT hu he ht) (.inl hu)
  exact (noise_iff h hu he).trans (or_iff_right (not_le.mpr hu)).symm

theorem noise_mono (h : 1 ≤ B) (hT : 0 < T) {ν : ℝ} (hv : 0 ≤ ν) (e : ν ≤ η)
    (hm : ∀ t ∈ Icc 0 T, cost B T η t ≤ cost B T η T) :
    ∀ t ∈ Icc 0 T, cost B T ν t ≤ cost B T ν T := by
  rw [all_times h hT hv]
  exact ((all_times h hT (hv.trans e)).mp hm).imp_right e.trans

theorem noise_positive (h : 1 ≤ B) (hl : 1 < T) : 0 < noiseLimit B T := by
  obtain ⟨η,hη,j⟩ := ((peak_eventually h (zero_lt_one.trans hl)).and
    (show ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η from self_mem_nhdsWithin)).exists
  exact j.trans_le ((noise_iff h hl j.le).mp (fun t ht => by rw [endpoint];exact hη t ht))

theorem cutoff_positive (h : 1 ≤ B) (hl : 1 < T) : 0 < cutoff B T := by
  refine (cutoff_bounds h hl).1.lt_of_ne ?_
  intro e
  have q := noise_positive h hl
  rw [noiseLimit,← e,signal_zero h] at q
  norm_num at q

theorem noise_greatest (h : 1 ≤ B) (hl : 1 < T) :
    IsGreatest {η : ℝ | 0 ≤ η ∧ ∀ t ∈ Icc 0 T, cost B T η t ≤ cost B T η T}
      (noiseLimit B T) := by
  have e := (noise_positive h hl).le
  exact ⟨⟨e,(noise_iff h hl e).mpr le_rfl⟩,fun _ hx => (noise_iff h hl hx.1).mp hx.2⟩

theorem noise_range (h : 1 ≤ B) (hl : 1 < T) : noiseLimit B T ∈ Ioc 0 (threshold B T) :=
  ⟨noise_positive h hl,threshold_necessary h hl (noise_positive h hl).le (noise_greatest h hl).1.2⟩

theorem short_noise (h : 1 ≤ B) (hl : 1 < T) (hu : T ≤ turn) :
    noiseLimit B T = threshold B T :=
  (noise_range h hl).2.antisymm ((noise_iff h hl (threshold_pos h hl).le).mp
    ((threshold_iff h hl hu (threshold_pos h hl).le).mpr le_rfl))

theorem long_noise (h : 1 ≤ B) (ht : 8 ≤ T) :
    noiseLimit B T < signal B (63/64*critical T)/2 := by
  have hl : 1 < T := by linarith only [ht]
  obtain ⟨_,a,j,_,q⟩ := strict_late h ht
  exact lt_of_not_ge fun e => (not_le.mpr q) ((noise_iff h hl a.1.le).mpr e 1 j)

end Limit

section Polynomial

open Polynomial

def timeWeight : ℝ[X] := X*(1+X^2)

def lagNumerator (T : ℝ) : ℝ[X] := C (clock T)*timeWeight - C (1/4:ℝ)*X^3

def ratioNumerator (T : ℝ) : ℝ[X] := C (2*rate T)*(1+X^2)^3

def quartic (B : ℝ) (p : ℝ[X]) : ℝ[X] :=
  (C B * timeWeight^2 + p^2) * (C (B+1) * timeWeight^2 - p^2)

/-- A polynomial in the original time. No logarithm or square root
of a function of this variable is needed for the sign test. -/
def testPoly (B T m : ℝ) : ℝ[X] :=
  C (product B 0) * quartic B (lagNumerator T + ratioNumerator T * C m) -
    C (product B (m^2)) * quartic B (lagNumerator T)

theorem weight_eval (t : ℝ) : timeWeight.eval t = t*(1+t^2) := by
  simp only [timeWeight,eval_mul,eval_add,eval_X,eval_one,eval_pow]

theorem lag_eval (T t : ℝ) :
    (lagNumerator T).eval t = timeWeight.eval t * (clock T-clock t) := by
  simp only [lagNumerator,eval_sub,eval_mul,eval_C,eval_pow,eval_X,weight_eval]
  unfold clock
  have j : 0 < 1+t^2 := by positivity
  have k : 0 < 1+T^2 := by positivity
  field_simp
  ring

theorem ratio_eval (T : ℝ) (ht : 0 < t) :
    (ratioNumerator T).eval t = timeWeight.eval t * scale T t := by
  simp only [ratioNumerator,eval_mul,eval_C,eval_add,eval_one,eval_pow,eval_X,weight_eval]
  rw [scale,show rate t = t/(2*(1+t^2)^2) from rfl]
  have j : 0 < 1+t^2 := by positivity
  field_simp
  ring

theorem quartic_eval (B : ℝ) {p : ℝ[X]} {x : ℝ} (hp : p.eval t = timeWeight.eval t * x) :
    (quartic B p).eval t = timeWeight.eval t ^ 4 * product B (x^2) := by
  simp only [quartic,eval_mul,eval_add,eval_sub,eval_C,eval_pow,hp,product]
  ring

theorem test_eval (B T m : ℝ) (ht : 0 < t) :
    (testPoly B T m).eval t = timeWeight.eval t ^ 4 *
      (m * margin B (clock T-clock t) (scale T t) m) := by
  have a : (lagNumerator T + ratioNumerator T * C m).eval t =
      timeWeight.eval t * (clock T-clock t + scale T t*m) := by
    rw [eval_add,eval_mul,eval_C,lag_eval,ratio_eval T ht]
    ring
  rw [testPoly,eval_sub,eval_mul,eval_mul,eval_C,eval_C,
    quartic_eval B a,quartic_eval B (lag_eval T t),← cubic_identity]
  ring

theorem test_nonneg (h : 1 ≤ B) (ht : t ∈ Icc crest T) (hm : 0 ≤ m) :
    0 ≤ (testPoly B T m).eval t ↔ 0 ≤ margin B (clock T-clock t) (scale T t) m := by
  have p := crest_pos.trans_le ht.1
  have w : 0 < timeWeight.eval t := by rw [weight_eval];positivity
  rw [test_eval B T m p,mul_nonneg_iff_of_pos_left (pow_pos w 4)]
  rcases hm.eq_or_lt with e|e
  · rw [← e,zero_mul]
    exact iff_of_true le_rfl (margin_start h
      (Icc_subset_Icc_right (clock_box T).2 (clock_lag ⟨p.le,ht.2⟩)) (scale_range ht).1.le)
  exact mul_nonneg_iff_of_pos_left e

theorem weight_degree : timeWeight.natDegree ≤ 3 := by
  rw [timeWeight]
  have k : (1+X^2 : ℝ[X]).natDegree ≤ 2 := (natDegree_add_le _ _).trans (by simp)
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_X.le) k)

theorem lag_degree (T : ℝ) : (lagNumerator T).natDegree ≤ 3 := by
  rw [lagNumerator]
  exact (natDegree_sub_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans weight_degree)
    ((natDegree_C_mul_le _ _).trans (natDegree_X_pow 3).le))

theorem ratio_degree (T : ℝ) : (ratioNumerator T).natDegree ≤ 6 := by
  rw [ratioNumerator]
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_pow]
  have k : (1+X^2 : ℝ[X]).natDegree ≤ 2 := (natDegree_add_le _ _).trans (by simp)
  exact Nat.mul_le_mul_left _ k

theorem quartic_degree (B : ℝ) {p : ℝ[X]} (hp : p.natDegree ≤ 6) :
    (quartic B p).natDegree ≤ 24 := by
  have h : (p^2).natDegree ≤ 12 := by rw [natDegree_pow];exact Nat.mul_le_mul_left _ hp
  have q (r : ℝ) : (C r * timeWeight^2).natDegree ≤ 12 := by
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_pow]
    exact (Nat.mul_le_mul_left _ weight_degree).trans (by decide)
  unfold quartic
  exact natDegree_mul_le.trans (Nat.add_le_add
    ((natDegree_add_le _ _).trans (max_le (q _) h)) ((natDegree_sub_le _ _).trans (max_le (q _) h)))

theorem test_degree (B T m : ℝ) : (testPoly B T m).natDegree ≤ 24 := by
  have k : (lagNumerator T).natDegree ≤ 6 := (lag_degree T).trans (by decide)
  have q : (lagNumerator T + ratioNumerator T * C m).natDegree ≤ 6 :=
    (natDegree_add_le _ _).trans (max_le k ((natDegree_mul_C_le _ _).trans (ratio_degree T)))
  unfold testPoly
  exact (natDegree_sub_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (quartic_degree B q))
    ((natDegree_C_mul_le _ _).trans (quartic_degree B k)))

end Polynomial

section Test

open Polynomial

def samples (T : ℝ) (p : ℝ[X]) : Finset ℝ :=
  insert crest ((derivative p).roots.toFinset.filter fun t => crest < t ∧ t < T)

theorem sample_interval {p : ℝ[X]} (hc : crest ≤ T) (ht : t ∈ samples T p) :
    t ∈ Icc crest T := by
  rcases Finset.mem_insert.mp ht with rfl|k
  · exact ⟨le_rfl,hc⟩
  exact Ioo_subset_Icc_self (Finset.mem_filter.mp k).2

theorem sample_count (B T m : ℝ) : (samples T (testPoly B T m)).card ≤ 24 := by
  let q := testPoly B T m
  have s : (derivative q).natDegree ≤ 23 :=
    (natDegree_derivative_le q).trans (Nat.sub_le_sub_right (test_degree B T m) 1)
  have c : (derivative q).roots.toFinset.card ≤ 23 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans s)
  exact (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_filter_le _ _).trans c) _)

theorem test_right (hT : 0 < T) (B m : ℝ) : (testPoly B T m).eval T = 0 := by
  rw [test_eval B T m hT,sub_self,scale,div_self (rate_pos hT).ne']
  simp [margin,increment]

theorem sign_test (hc : crest ≤ T) {p : ℝ[X]} (hT : 0 ≤ p.eval T) :
    (∀ t ∈ Icc crest T, 0 ≤ p.eval t) ↔ ∀ t ∈ samples T p, 0 ≤ p.eval t := by
  refine ⟨fun h t ht => h t (sample_interval hc ht),fun h => ?_⟩
  have a : 0 ≤ p.eval crest := h _ (Finset.mem_insert_self _ _)
  have cont : Continuous (fun x => p.eval x) := continuous_iff_continuousAt.mpr
    fun x => (p.hasDerivAt x).continuousAt
  obtain ⟨t,ht,e⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hc) cont.continuousOn
  suffices k : 0 ≤ p.eval t from fun _ hx => k.trans (e hx)
  rcases ht.1.eq_or_lt with rfl|v
  · exact a
  rcases ht.2.eq_or_lt with rfl|w
  · exact hT
  by_cases z : derivative p = 0
  · have f := eq_C_of_derivative_eq_zero z
    rw [f,eval_C]
    rwa [f,eval_C] at a
  have f := (e.isLocalMin (Icc_mem_nhds v w)).hasDerivAt_eq_zero (p.hasDerivAt t)
  have k : t ∈ (derivative p).roots := (mem_roots z).mpr f
  exact h t (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr k,v,w⟩))

/-- A finite real-algebraic predicate, including the endpoint case.
The implicit input is m = min of the available amplitude and
the amplitude allowed by the terminal observation. -/
def passes (B T m : ℝ) :=
  m ≤ critical T ∧ (turn < T → ∀ t ∈ samples T (testPoly B T m),
    0 ≤ (testPoly B T m).eval t)

theorem passes_iff (h : 1 ≤ B) (hl : 1 < T) (hm : 0 ≤ m) :
    passes B T m ↔ m ≤ cutoff B T := by
  have r := sign_test (crest_small.le.trans hl.le) (test_right (zero_lt_one.trans hl) B m).ge
  rw [← allowed_iff h hl hm]
  refine ⟨fun z => ⟨⟨hm,z.1⟩,fun p t ht => (test_nonneg h ht hm).mp (r.mpr (z.2 p) t ht)⟩,
    fun z => ⟨z.1.2,fun p => r.mp fun t ht => (test_nonneg h ht hm).mpr (z.2 p t ht)⟩⟩

/-- For arbitrary admissible data, deciding global maximality at T
reduces to a scalar test and at most 24 evaluations of a polynomial
of degree at most 24. Roots and comparisons here are exact reals. -/
theorem finite_iff (h : 1 ≤ B) (hT : 0 < T) (he : 0 ≤ η) :
    (∀ t ∈ Icc 0 T, cost B T η t ≤ cost B T η T) ↔
      T ≤ 1 ∨ passes B T (gap B (clock T) η 0) := by
  rcases le_or_gt T 1 with hu|hu
  · exact iff_of_true (fun _ ht => early h hT hu he ht) (.inl hu)
  rw [or_iff_right (not_le.mpr hu),passes_iff h hu
    (gap_range h (clock_box T) he ⟨le_rfl,(clock_box T).1⟩).1,amplitude_iff h hu he]

theorem finite_signal (h : 1 ≤ B) (hl : 1 < T) (hm : m ∈ Ioo 0 (clock T)) :
    (∀ t ∈ Icc 0 T, cost B T (signal B m/2) t ≤ cost B T (signal B m/2) T) ↔
      passes B T m := by
  have p := increasing h ⟨le_rfl,by norm_num⟩ ⟨hm.1.le,hm.2.le.trans (clock_box T).2⟩ hm.1
  rw [signal_zero h] at p
  rw [finite_iff h (zero_lt_one.trans hl) (half_pos p).le,or_iff_right (not_le.mpr hl),
    signal_gap h hm]

end Test

section Contact

def dividedLag (T t : ℝ) := (T+t)/(4*(1+t^2)*(1+T^2))

def dividedRate (T t : ℝ) := (t*T*(2+T^2+T*t+t^2)-1)/(t*(1+T^2)^2)

/-- Continuous extension of the test divided by the forced zero at T. -/
def dividedMargin (B T m t : ℝ) :=
  let D := dividedLag T t
  let W := dividedRate T t
  let d := clock T-clock t
  let a := scale T t
  B*(B+1)*(D*(2*a*(1-2*d^2)-6*d*a^2*m-4*a^3*m^2) -
    W*(1+a)*chord (1+a^2) m) - D*d*(1-d^2)*chord 1 m

theorem lag_split (T t : ℝ) : clock T - clock t = (T-t)*dividedLag T t := by
  rw [clock_step,dividedLag,mul_div_assoc]

theorem scale_split (ht : 0 < t) (T : ℝ) : 1-scale T t = (T-t)*dividedRate T t := by
  unfold scale rate dividedRate
  have j : 0 < 1+t^2 := by positivity
  have k : 0 < 1+T^2 := by positivity
  field_simp
  ring

theorem margin_split (B T m : ℝ) (ht : 0 < t) :
    margin B (clock T-clock t) (scale T t) m = (T-t)*dividedMargin B T m t := by
  have j : 1 - (scale T t)^2 = (T-t)*dividedRate T t * (1+scale T t) := by
    rw [← scale_split ht]
    ring
  unfold dividedMargin margin increment
  rw [j,lag_split]
  ring

theorem divided_right (B m : ℝ) (hT : 0 < T) :
    dividedMargin B T m T = 2*B*(B+1)*(1-2*m^2)*(rate T - decline T*m) := by
  have u : 0 < 1+T^2 := by positivity
  have e : dividedLag T T = rate T := by unfold dividedLag rate;field_simp;ring
  have f : dividedRate T T = decline T := by unfold dividedRate decline;field_simp;ring
  simp only [dividedMargin,e,f,scale,div_self (rate_pos hT).ne',sub_self,chord]
  ring

theorem divided_right_pos (h : 1 ≤ B) (hl : 1 < T) (hm : m ∈ Ico 0 (critical T)) :
    0 < dividedMargin B T m T := by
  rw [divided_right B m (zero_lt_one.trans hl)]
  have hB := one_pos.trans_le h
  have s := hm.2.le.trans ((critical_range hl).2.le.trans (clock_box T).2)
  have f : 0 < 1-2*m^2 := by linarith only [pow_le_pow_left₀ hm.1 s 2]
  have p := sub_pos.mpr ((lt_div_iff₀' (decline_pos hl)).mp hm.2)
  positivity

theorem divided_cont (B T : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => dividedMargin B T p.1 p.2) (univ ×ˢ Ici crest) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have q : 0 < x.2 := crest_pos.trans_le hx.2
  have pd : 0 < 1+x.2^2 := by positivity
  have u : 0 < 1+T^2 := by positivity
  unfold dividedMargin dividedLag dividedRate clock scale rate chord
  fun_prop (disch := positivity)

theorem divided_closed (B T : ℝ) :
    IsClosed {m : ℝ | m ∈ Icc 0 (critical T) ∧
      ∃ t ∈ Icc crest T, dividedMargin B T m t ≤ 0} := by
  let K := Icc 0 (critical T) ×ˢ Icc crest T
  let f := fun p : ℝ × ℝ => dividedMargin B T p.1 p.2
  have c : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have g : ContinuousOn f K := (divided_cont B T).mono (fun _ ht => ⟨mem_univ _,ht.2.1⟩)
  have p : IsCompact (K ∩ f ⁻¹' Iic 0) := by
    exact c.of_isClosed_subset (c.isClosed.isClosed_le g continuousOn_const) inter_subset_left
  have eq : {m : ℝ | m ∈ Icc 0 (critical T) ∧ ∃ t ∈ Icc crest T, dividedMargin B T m t ≤ 0} =
      Prod.fst '' (K ∩ f ⁻¹' Iic 0) := by
    ext x
    exact ⟨fun ⟨hx,t,ht,e⟩ => ⟨(x,t),⟨⟨hx,ht⟩,e⟩,rfl⟩,fun ⟨p,⟨⟨hx,ht⟩,e⟩,g⟩ =>
      g ▸ ⟨hx,p.2,ht,e⟩⟩
  rw [eq]
  exact (p.image continuous_fst).isClosed

theorem touches (h : 1 ≤ B) (hu : turn < T) (hc : cutoff B T < critical T) :
    ∃ t ∈ Ico crest T, margin B (clock T-clock t) (scale T t) (cutoff B T) = 0 := by
  have hl := unit_le_turn.trans_lt hu
  have b := cutoff_bounds h hl
  have aux : ∃ t ∈ Icc crest T, dividedMargin B T (cutoff B T) t ≤ 0 := by
    by_contra no
    let L := {m : ℝ | m ∈ Icc 0 (critical T) ∧
      ∃ t ∈ Icc crest T, dividedMargin B T m t ≤ 0}
    have notin : cutoff B T ∈ Lᶜ := fun s => no s.2
    have g : Lᶜ ∈ 𝓝 (cutoff B T) := (divided_closed B T).isOpen_compl.mem_nhds notin
    have j : ∀ᶠ m in 𝓝[>] (cutoff B T), m ∈ Lᶜ :=
      mem_nhdsWithin_of_mem_nhds g
    obtain ⟨m,hm,r⟩ := (j.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT hc))).exists
    have p : m ∈ Icc 0 (critical T) := ⟨b.1.trans r.1.le,r.2⟩
    refine (not_le.mpr r.1) ((greatest h hl).2 (show m ∈ allowed B T from ⟨p,?_⟩))
    intro _ t ht
    have k : 0 < dividedMargin B T m t := lt_of_not_ge fun a => hm ⟨p,t,ht,a⟩
    rw [margin_split B T m (crest_pos.trans_le ht.1)]
    exact mul_nonneg (sub_nonneg.mpr ht.2) k.le
  obtain ⟨t,ht,v⟩ := aux
  have e := ht.2.lt_of_ne fun eq =>
    (not_le.mpr (divided_right_pos h hl ⟨b.1,hc⟩)) (eq ▸ v)
  refine ⟨t,⟨ht.1,e⟩,le_antisymm ?_ ((greatest h hl).1.2 hu t ht)⟩
  rw [margin_split B T _ (crest_pos.trans_le ht.1)]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr e.le) v

end Contact

section Certificate

open Polynomial

theorem sample_touch (h : 1 ≤ B) (hu : turn < T) (hc : cutoff B T < critical T) :
    ∃ t ∈ samples T (testPoly B T (cutoff B T)),
      (testPoly B T (cutoff B T)).eval t = 0 := by
  let p := testPoly B T (cutoff B T)
  have hl := unit_le_turn.trans_lt hu
  obtain ⟨t,ht,e⟩ := touches h hu hc
  have v : p.eval t = 0 := by
    unfold p
    rw [test_eval B T _ (crest_pos.trans_le ht.1),e,mul_zero,mul_zero]
  rcases ht.1.eq_or_lt with rfl|u
  · exact ⟨crest,Finset.mem_insert_self _ _,v⟩
  by_cases z : derivative p = 0
  · exact ⟨crest,Finset.mem_insert_self _ _,by
      change p.eval crest = 0
      rw [eq_C_of_derivative_eq_zero z,eval_C]
      rwa [eq_C_of_derivative_eq_zero z,eval_C] at v⟩
  have a : IsMinOn (fun x => p.eval x) (Icc crest T) t := by
    intro x hx
    change p.eval t ≤ p.eval x
    rw [v]
    exact (test_nonneg h hx (cutoff_bounds h hl).1).mpr ((greatest h hl).1.2 hu x hx)
  have w := (a.isLocalMin (Icc_mem_nhds u ht.2)).hasDerivAt_eq_zero (p.hasDerivAt t)
  have k := (mem_roots z).mpr w
  exact ⟨t,Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr k,u,ht.2⟩),v⟩

theorem interior_margin (h : 1 ≤ B) (hu : turn < T) (ht : t ∈ Ico crest T)
    (hm : m ∈ Ico 0 (cutoff B T)) :
    0 < margin B (clock T-clock t) (scale T t) m := by
  have hl := unit_le_turn.trans_lt hu
  have tx := crest_pos.trans_le ht.1
  have v : clock T-clock t ∈ Ioc (0:ℝ) (1/4) :=
    ⟨sub_pos.mpr (clock_strict tx.le (tx.le.trans ht.2.le) ht.2),
      (clock_lag ⟨tx.le,ht.2.le⟩).2.trans (clock_box T).2⟩
  have tr := (cutoff_range h hl).2.le.trans (clock_box T).2
  have r := scale_range (show t ∈ Icc crest T from Ico_subset_Icc_self ht)
  exact lt_of_le_of_lt ((greatest h hl).1.2 hu t (Ico_subset_Icc_self ht))
    (margin_strict h v ⟨r.1.le,r.2⟩ ⟨hm.1,hm.2.le.trans tr⟩
      ⟨(cutoff_bounds h hl).1,tr⟩ hm.2)

/-- The threshold itself can be certified without evaluating a
supremum. A feasible positive amplitude is the last feasible one
exactly if a finite test is tight, or the local bound is active. -/
theorem cutoff_certificate (h : 1 ≤ B) (hl : 1 < T) (hm : 0 < m) :
    m = cutoff B T ↔ passes B T m ∧
      (m = critical T ∨ (turn < T ∧ ∃ t ∈ samples T (testPoly B T m),
        (testPoly B T m).eval t = 0)) := by
  constructor
  · intro e
    rw [e]
    refine ⟨(passes_iff h hl (cutoff_bounds h hl).1).mpr le_rfl,?_⟩
    rcases (cutoff_bounds h hl).2.eq_or_lt with eq|k
    · exact Or.inl eq
    have hu : turn < T := lt_of_not_ge fun u => (not_le.mpr k)
      ((passes_iff h hl (critical_range hl).1.le).mp ⟨le_rfl,fun e => (not_lt.mpr u e).elim⟩)
    exact Or.inr ⟨hu,sample_touch h hu k⟩
  rintro ⟨p,u|⟨hu,t,ht,g⟩⟩
  · exact ((passes_iff h hl hm.le).mp p).antisymm ((cutoff_bounds h hl).2.trans_eq u.symm)
  refine ((passes_iff h hl hm.le).mp p).eq_of_not_lt ?_
  intro k
  have v : t ∈ Ico crest T := by
    rcases Finset.mem_insert.mp ht with rfl|s
    · exact ⟨le_rfl,crest_small.trans hl⟩
    exact Ioo_subset_Ico_self (Finset.mem_filter.mp s).2
  have e := crest_pos.trans_le v.1
  rw [test_eval B T m e] at g
  have q : 0 < timeWeight.eval t := by rw [weight_eval];positivity
  exact (mul_pos (pow_pos q 4) (mul_pos hm (interior_margin h hu v ⟨hm.le,k⟩))).ne' g

end Certificate

section StrictShort

theorem gap_positive (h : 1 ≤ B) (hT : 0 < T) (he : 0 < η) :
    0 < gap B (clock T) η 0 := by
  apply lt_of_not_ge
  intro g
  have k := (endpoint_le h (clock_box T) he.le ⟨le_rfl,clock_pos hT⟩).mp g
  rw [signal_zero h] at k
  linarith only [he,k]

theorem endpoint_positive (h : 1 ≤ B) (hT : 0 < T) (he : 0 < η) :
    0 < cost B T η T := by
  rw [endpoint]
  exact mul_pos (rate_pos hT) (gap_positive h hT he)

theorem price_strict (hT : 0 < T) (hu : T ≤ turn) (ht : t ∈ Ioo 0 T) :
    0 < price (decline T) t := by
  apply pos_of_mul_pos_left _ (show 0 ≤ T*(1+T^2) by positivity)
  rw [boundary_price hT]
  apply mul_pos (sub_pos.mpr ht.2)
  have e : T*t ≤ turn^2 := (mul_le_mul_of_nonneg_left ht.2.le hT.le).trans
    (by rw [← sq];exact pow_le_pow_left₀ hT.le hu 2)
  have b : 3*turn^2 ≥ 6 := by
    rw [turn_square]
    have p : 3/2 ≤ Real.sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith only [p]
  have q : 1+6*turn^2-3*(turn^2)^2 = 0 := by
    rw [turn_square]
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have j := mul_nonneg (sub_nonneg.mpr e)
    (show 0 ≤ 3*(turn^2+T*t)-6 by linarith only [mul_pos hT ht.1,b])
  linarith only [q,j,pow_pos (sub_pos.mpr ht.2) 2]

theorem strict_clock (hT : 0 < T) (hu : T ≤ turn) (ht : t ∈ Ico 0 T) :
    rate t < rate T + decline T * (clock T-clock t) := by
  let K := decline T
  have j : StrictMonoOn (fun x => rate x + K * clock x) (Icc 0 T) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x _ => (corr_deriv K x).continuousAt.continuousWithinAt) ?_
    intro y hy
    rw [interior_Icc] at hy
    rw [(corr_deriv K y).deriv]
    exact div_pos (price_strict hT hu hy) (by positivity)
  have k := j (Ico_subset_Icc_self ht) (right_mem_Icc.mpr hT.le) ht.2
  dsimp only [K] at k
  linarith only [k]

/-- On short horizons, uniqueness of the terminal maximizer persists
even at the largest admissible noise. -/
theorem short_unique (h : 1 ≤ B) (hT : 0 < T) (hu : T ≤ turn) (he : 0 < η)
    (p : ∀ t ∈ Icc 0 T, cost B T η t ≤ cost B T η T)
    (ht : t ∈ Ico 0 T) : cost B T η t < cost B T η T := by
  let K := max (decline T) 0
  let V := rate T + K * (clock T-clock t)
  have hc := necessary h hT he.le p
  have g := clock_lag (Ico_subset_Icc_self ht)
  have kc : K * gap B (clock T) η 0 ≤ rate T := by
    rw [show K = max _ _ from rfl,max_mul_of_nonneg _ _ (gap_positive h hT he).le,zero_mul]
    exact max_le hc (rate_pos hT).le
  have v : rate t < V := (strict_clock hT hu ht).trans_le (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (le_max_left _ _) g.1))
  have z := gap_range h (clock_box T) he.le g
  rcases z.1.eq_or_lt with e|e
  · rw [cost,← e,mul_zero]
    exact endpoint_positive h hT he
  rw [cost,endpoint]
  exact (mul_lt_mul_of_pos_right v e).trans_le
    (weighted_tight h (clock_box T) he.le g (le_max_right _ _) kc le_rfl)

end StrictShort

section StrictLate

theorem entropy_cubic_lt (h : 1 ≤ B) (hd : d ∈ Icc (0:ℝ) (1/4))
    (hm : m ∈ Icc (0:ℝ) (1/4)) (hp : d+a*m ∈ Icc (0:ℝ) (1/4)) :
    signal B m < signal B (d+a*m) - signal B d ↔ 0 < m * margin B d a m := by
  have p := one_pos.trans_le h
  have pm := product_pos p (square hm)
  have pq := product_pos p (square hp)
  have pd := product_pos p (square hd)
  have po := product_pos p (u:=0) ⟨le_rfl,by norm_num⟩
  unfold signal
  rw [rise_diff p (square hd) (square hp),rise,
    Real.log_lt_log_iff (div_pos pm po) (div_pos pq pd),div_lt_div_iff₀ po pd,
    ← cubic_identity,sub_pos,mul_comm (product B (m^2))]

theorem strict_cost (h : 1 ≤ B) (hu : turn < T) (he : 0 < η)
    (hm : m ∈ Icc 0 (critical T)) (eq : m = gap B (clock T) η 0)
    (ht : t ∈ Icc crest T) :
    cost B T η t < cost B T η T ↔ 0 < margin B (clock T-clock t) (scale T t) m := by
  have hₜ := crest_pos.trans_le ht.1
  have hT := turn_pos.trans hu
  have p := rate_pos hₜ
  have u : m < clock T := hm.2.trans_lt (critical_range (unit_le_turn.trans_lt hu)).2
  have g : 0 < m := eq.symm ▸ gap_positive h hT he
  have k := room hu ht hm
  have l := clock_lag (show t ∈ Icc 0 T from ⟨hₜ.le,ht.2⟩)
  have r := mul_nonneg (scale_range ht).1.le hm.1
  have e : signal B m = 2*η := by
    rw [eq]
    exact endpoint_eq h (clock_box T) he.le (eq.symm.trans_lt u)
  rw [endpoint,cost,← eq,← lt_div_iff₀' p,mul_div_right_comm,← not_le]
  change (¬ scale T t * m ≤ gap B (clock T) η (clock T-clock t)) ↔ _
  rw [gap_le_iff h (clock_box T) he.le l r,and_iff_right k.le,not_le,← e]
  exact (entropy_cubic_lt h (Icc_subset_Icc_right (clock_box T).2 l)
    ⟨hm.1,u.le.trans (clock_box T).2⟩
    ⟨add_nonneg l.1 r,k.le.trans (clock_box T).2⟩).trans (mul_pos_iff_of_pos_left g)

theorem cutoff_iff_tight (h : 1 ≤ B) (hl : 1 < T) :
    noiseLimit B T = threshold B T ↔ cutoff B T = critical T := by
  have c := (critical_range hl).2.le.trans (clock_box T).2
  have a := Icc_subset_Icc_right c (cutoff_bounds h hl)
  have b : critical T ∈ Icc (0:ℝ) (1/4) := ⟨(critical_range hl).1.le,c⟩
  unfold noiseLimit threshold
  exact (div_left_inj' (by norm_num : (2:ℝ) ≠ 0)).trans ((increasing h).eq_iff_eq a b)

/-- A strict loss in the local noise bound forces a genuine tie with
an earlier time at the corrected threshold. -/
theorem earlier_tie (h : 1 ≤ B) (hl : 1 < T) (e : noiseLimit B T < threshold B T) :
    ∃ t ∈ Ico crest T, cost B T (noiseLimit B T) t = cost B T (noiseLimit B T) T := by
  have hu := lt_of_not_ge fun u => e.ne (short_noise h hl u)
  have k := (cutoff_bounds h hl).2.lt_of_ne (mt (cutoff_iff_tight h hl).mpr e.ne)
  obtain ⟨t,ht,f⟩ := touches h hu k
  have z : cutoff B T = gap B (clock T) (noiseLimit B T) 0 :=
    (signal_gap h ⟨cutoff_positive h hl,(cutoff_range h hl).2⟩).symm
  have a := (noise_greatest h hl).1.2 t ⟨crest_pos.le.trans ht.1,ht.2.le⟩
  refine ⟨t,ht,a.eq_of_not_lt ?_⟩
  exact fun v => f.not_gt ((strict_cost h hu (noise_positive h hl)
    (cutoff_bounds h hl) z (Ico_subset_Icc_self ht)).mp v)

theorem earlier_long (h : 1 ≤ B) (ht : 8 ≤ T) :
    ∃ t ∈ Ico crest T, cost B T (noiseLimit B T) t = cost B T (noiseLimit B T) T := by
  have hl : 1 < T := by linarith only [ht]
  apply earlier_tie h hl
  refine (noise_range h hl).2.lt_of_ne ?_
  intro e
  have k := (noise_greatest h hl).1.2 1 ⟨zero_le_one,hl.le⟩
  rw [e] at k
  exact (not_le.mpr (late h ht).2) k

theorem limit_unique (h : 1 ≤ B) (hl : 1 < T) (he : 0 < η)
    (hm : η < noiseLimit B T) (ht : t ∈ Ico 0 T) : cost B T η t < cost B T η T := by
  have hT := zero_lt_one.trans hl
  rcases le_or_gt T turn with hu|hu
  · exact short_unique h hT hu he ((noise_iff h hl he.le).mpr hm.le) ht
  let m := gap B (clock T) η 0
  have b : m ≤ cutoff B T := (amplitude_iff h hl he.le).mp ((noise_iff h hl he.le).mpr hm.le)
  have g := gap_positive h hT he
  have k : m < cutoff B T := by
    refine b.lt_of_ne ?_
    intro u
    have q := endpoint_eq h (clock_box T) he.le (u.trans_lt (cutoff_range h hl).2)
    change signal B m = 2*η at q
    rw [u] at q
    unfold noiseLimit at hm
    linarith only [hm,q]
  have valid (t : ℝ) (v : t ∈ Ico crest T) : cost B T η t < cost B T η T :=
    (strict_cost h hu he ⟨g.le,b.trans (cutoff_bounds h hl).2⟩ rfl (Ico_subset_Icc_self v)).mpr
      (interior_margin h hu v ⟨g.le,k⟩)
  rcases le_total crest t with a|a
  · exact valid _ ⟨a,ht.2⟩
  have e := crest_small.trans hl
  exact (before_crest h he.le e.le ⟨ht.1,a⟩).trans_lt (valid _ ⟨le_rfl,e⟩)

end StrictLate

end Kasumi.Onset.Power
end

#print axioms Kasumi.Onset.Power.crest_sq
#print axioms Kasumi.Onset.Power.crest_pos
#print axioms Kasumi.Onset.Power.crest_small
#print axioms Kasumi.Onset.Power.crest_clock
#print axioms Kasumi.Onset.Power.rate_up
#print axioms Kasumi.Onset.Power.rate_down
#print axioms Kasumi.Onset.Power.before_crest
#print axioms Kasumi.Onset.Power.after_crest
#print axioms Kasumi.Onset.Power.critical_small
#print axioms Kasumi.Onset.Power.scale_range
#print axioms Kasumi.Onset.Power.room
#print axioms Kasumi.Onset.Power.cubic_identity
#print axioms Kasumi.Onset.Power.chord_up
#print axioms Kasumi.Onset.Power.increment_bound_pos
#print axioms Kasumi.Onset.Power.term_anti
#print axioms Kasumi.Onset.Power.margin_anti
#print axioms Kasumi.Onset.Power.margin_strict
#print axioms Kasumi.Onset.Power.margin_start
#print axioms Kasumi.Onset.Power.margin_cont
#print axioms Kasumi.Onset.Power.entropy_bound
#print axioms Kasumi.Onset.Power.endpoint_eq
#print axioms Kasumi.Onset.Power.entropy_cubic
#print axioms Kasumi.Onset.Power.checked_gap
#print axioms Kasumi.Onset.Power.checked_cost
#print axioms Kasumi.Onset.Power.amplitude_rule
#print axioms Kasumi.Onset.Power.zero_allowed
#print axioms Kasumi.Onset.Power.compact_allowed
#print axioms Kasumi.Onset.Power.greatest
#print axioms Kasumi.Onset.Power.cutoff_bounds
#print axioms Kasumi.Onset.Power.cutoff_range
#print axioms Kasumi.Onset.Power.allowed_iff
#print axioms Kasumi.Onset.Power.amplitude_iff
#print axioms Kasumi.Onset.Power.noise_iff
#print axioms Kasumi.Onset.Power.all_times
#print axioms Kasumi.Onset.Power.noise_mono
#print axioms Kasumi.Onset.Power.noise_positive
#print axioms Kasumi.Onset.Power.cutoff_positive
#print axioms Kasumi.Onset.Power.noise_greatest
#print axioms Kasumi.Onset.Power.noise_range
#print axioms Kasumi.Onset.Power.short_noise
#print axioms Kasumi.Onset.Power.long_noise
#print axioms Kasumi.Onset.Power.weight_eval
#print axioms Kasumi.Onset.Power.lag_eval
#print axioms Kasumi.Onset.Power.ratio_eval
#print axioms Kasumi.Onset.Power.quartic_eval
#print axioms Kasumi.Onset.Power.test_eval
#print axioms Kasumi.Onset.Power.test_nonneg
#print axioms Kasumi.Onset.Power.weight_degree
#print axioms Kasumi.Onset.Power.lag_degree
#print axioms Kasumi.Onset.Power.ratio_degree
#print axioms Kasumi.Onset.Power.quartic_degree
#print axioms Kasumi.Onset.Power.test_degree
#print axioms Kasumi.Onset.Power.sample_interval
#print axioms Kasumi.Onset.Power.sample_count
#print axioms Kasumi.Onset.Power.test_right
#print axioms Kasumi.Onset.Power.sign_test
#print axioms Kasumi.Onset.Power.passes_iff
#print axioms Kasumi.Onset.Power.finite_iff
#print axioms Kasumi.Onset.Power.finite_signal
#print axioms Kasumi.Onset.Power.lag_split
#print axioms Kasumi.Onset.Power.scale_split
#print axioms Kasumi.Onset.Power.margin_split
#print axioms Kasumi.Onset.Power.divided_right
#print axioms Kasumi.Onset.Power.divided_right_pos
#print axioms Kasumi.Onset.Power.divided_cont
#print axioms Kasumi.Onset.Power.divided_closed
#print axioms Kasumi.Onset.Power.touches
#print axioms Kasumi.Onset.Power.sample_touch
#print axioms Kasumi.Onset.Power.interior_margin
#print axioms Kasumi.Onset.Power.cutoff_certificate
#print axioms Kasumi.Onset.Power.gap_positive
#print axioms Kasumi.Onset.Power.endpoint_positive
#print axioms Kasumi.Onset.Power.price_strict
#print axioms Kasumi.Onset.Power.strict_clock
#print axioms Kasumi.Onset.Power.short_unique
#print axioms Kasumi.Onset.Power.entropy_cubic_lt
#print axioms Kasumi.Onset.Power.strict_cost
#print axioms Kasumi.Onset.Power.cutoff_iff_tight
#print axioms Kasumi.Onset.Power.earlier_tie
#print axioms Kasumi.Onset.Power.earlier_long
#print axioms Kasumi.Onset.Power.limit_unique
