import power_decide
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Rational enclosures of the amplitude and noise limits.

The exact terminal predicate makes each amplitude bisection decisive.
A logarithmic series at the lower endpoint and a monotonicity estimate
control the noise error. Rounding outwards to a dyadic grid bounds the
number of output digits. The stopping depth is explicit. -/

namespace Kasumi.Onset.Power.Decision
open Set Filter Polynomial
open scoped Topology

section Bounds

variable {B T : ℚ} {n : ℕ} {p : ℚ × ℚ}

def bisect (B T : ℚ) (p : ℚ × ℚ) :=
  if p.1 = p.2 then p
  else
    let m := (p.1 + p.2)/2
    if passQ B T m then (m,p.2) else (p.1,m)

/-- Equal endpoints signal that the local cap was already exact. -/
def bracket (B T : ℚ) : ℕ → ℚ × ℚ
  | 0 =>
    let u := criticalQ T
    if passQ B T u then (u,u) else (0,u)
  | n+1 => bisect B T (bracket B T n)

structure Bracket (B T : ℚ) (n : ℕ) (p : ℚ × ℚ) : Prop where
  base : 0 ≤ p.1
  low : (p.1:ℝ) ≤ cutoff B T
  high : cutoff B T ≤ (p.2:ℝ)
  cap : p.2 ≤ criticalQ T
  width : p.2 - p.1 ≤ criticalQ T / 2^n
  exact_or_strict : p.1 = p.2 ∨ cutoff B T < (p.2:ℝ)

theorem bracket_start (h : 1 ≤ (B:ℝ)) (hT : 1 < (T:ℝ)) : Bracket B T 0 (bracket B T 0) := by
  have k := cutoff_bounds h hT
  have b : 0 < criticalQ T := by
    rw [← Rat.cast_pos (K:=ℝ),critical_real hT]
    exact (critical_range hT).1
  have e := k.2.trans_eq (critical_real hT).symm
  rw [bracket]
  split
  next ha =>
    have u := (pass_cutoff h hT (Rat.cast_pos.mpr b).le).mp ha
    exact ⟨b.le,u,e,le_rfl,by simp [b.le],.inl rfl⟩
  next ha =>
    exact ⟨le_rfl,by simpa using k.1,e,le_rfl,by simp,
      .inr (lt_of_not_ge fun z => ha ((pass_cutoff h hT (Rat.cast_pos.mpr b).le).mpr z))⟩

theorem bracket_step (h : 1 ≤ (B:ℝ)) (hT : 1 < (T:ℝ)) (w : Bracket B T n p) :
    Bracket B T (n+1) (bisect B T p) := by
  have a := w.base
  have e : p.1 ≤ p.2 := Rat.cast_le.mp (w.low.trans w.high)
  have z := a.trans e
  have v := z.trans w.cap
  rw [bisect]
  split
  next eq =>
    exact ⟨a,w.low,w.high,w.cap,by rw [eq,sub_self]; positivity,.inl eq⟩
  next neq =>
    have u := w.exact_or_strict.resolve_left neq
    let m := (p.1+p.2)/2
    have b : p.1 ≤ m := by unfold m; linarith only [e]
    have c : m ≤ p.2 := by unfold m; linarith only [e]
    have ht := pass_cutoff h hT (Rat.cast_nonneg.mpr (a.trans b))
    have hh : (p.2-p.1)/2 ≤ criticalQ T / 2^(n+1) := by
      rw [pow_succ,← div_div]
      exact div_le_div_of_nonneg_right w.width (by norm_num)
    have l : m-p.1 ≤ criticalQ T / 2^(n+1) := by unfold m; linarith only [hh]
    have r : p.2-m ≤ criticalQ T / 2^(n+1) := by unfold m; linarith only [hh]
    dsimp only
    split
    next j => exact ⟨a.trans b,ht.mp j,w.high,w.cap,r,.inr u⟩
    next j =>
      have t := lt_of_not_ge (mt ht.mpr j)
      exact ⟨a,w.low,t.le,c.trans w.cap,l,.inr t⟩

theorem bracket_correct (h : 1 ≤ (B:ℝ)) (hT : 1 < (T:ℝ)) (n : ℕ) :
    Bracket B T n (bracket B T n) := by
  induction n with
  | zero => exact bracket_start h hT
  | succ n ih => exact bracket_step h hT ih

theorem bracket_outcomes (h : 1 ≤ (B:ℝ)) (hT : 1 < (T:ℝ)) (w : Bracket B T n p) :
    terminal B T p.1 = some true ∧
    (if p.1 = p.2 then boundary B T p.1 = some true else terminal B T p.2 = some false) := by
  have a : 0 ≤ (p.1:ℝ) := Rat.cast_nonneg.mpr w.base
  have c : (p.2:ℝ) < clock T :=
    ((Rat.cast_le.mpr w.cap).trans_eq (critical_real hT)).trans_lt (critical_range hT).2
  have b := w.low.trans w.high
  have x := valid_real.mpr ⟨h,zero_lt_one.trans hT,a,b.trans c.le⟩
  have y := valid_real.mpr ⟨h,zero_lt_one.trans hT,a.trans b,c.le⟩
  have l : 1 < T := by exact_mod_cast hT
  constructor
  · rw [terminal,if_pos x,Option.some.injEq,Bool.or_eq_true]
    exact .inr ((pass_cutoff h hT a).mpr w.low)
  split
  next eq =>
    rw [boundary,if_pos x,Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq,
      contact_cutoff h hT a]
    exact ⟨l,w.low.antisymm (by rw [eq];exact w.high)⟩
  next neq =>
    have k := w.exact_or_strict.resolve_left neq
    have f := mt (pass_cutoff h hT (a.trans b)).mp (not_le.mpr k)
    simp [terminal,y,not_le.mpr l,Bool.eq_false_iff.mpr f]

end Bounds

section Noise
open Entropy

noncomputable def offset (B m : ℝ) := (product B (m^2)-product B 0)/product B 0

theorem floor (B : ℝ) (h : 1 ≤ B) : 2 ≤ product B 0 := by
  rw [product_zero]
  nlinarith only [h,sq_nonneg (B-1)]

theorem offset_range {B m : ℝ} (h : 1 ≤ B) (hm : m ∈ Icc (0:ℝ) (1/4)) :
    offset B m ∈ Icc (0:ℝ) (1/32) := by
  have u := floor B h
  have v := pow_le_pow_left₀ hm.1 hm.2 2
  have z : 0 < product B 0 := by linarith only [u]
  rw [offset,product_step,sub_zero,sub_zero]
  refine ⟨div_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [v])) z.le,
    (div_le_iff₀ z).mpr ?_⟩
  linarith only [v,u,sq_nonneg (m^2)]

theorem offset_signal {B : ℝ} (h : 1 ≤ B) (m : ℝ) :
    signal B m = Real.log (1- -offset B m) := by
  have u : product B 0 ≠ 0 := ne_of_gt (by linarith only [floor B h])
  rw [signal,rise,offset,sub_neg_eq_add,sub_div,div_self u,add_sub_cancel]

theorem growth {B s t : ℝ} (h : 1 ≤ B) (hs : s ∈ Icc (0:ℝ) (1/4))
    (ht : t ∈ Icc (0:ℝ) (1/4)) (e : s ≤ t) :
    signal B t - signal B s ≤ (t-s)/4 := by
  have b := one_pos.trans_le h
  have u := product_pos b (square hs)
  have v := product_pos b (square ht)
  have k := (floor B h).trans ((product_strict B).monotoneOn
    ⟨le_rfl,by norm_num⟩ (square hs) (sq_nonneg _))
  rw [signal,signal,rise_diff b (square hs) (square ht)]
  refine (Real.log_le_sub_one_of_pos (div_pos v u)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ u]
  linarith only [denominator_gain B hs ht e,
    mul_le_mul_of_nonneg_left k (sub_nonneg.mpr e)]

def offsetQ (B m : ℚ) := (thermal B (m^2)-thermal B 0)/thermal B 0

theorem offset_real (B m : ℚ) : (offsetQ B m : ℝ) = offset B m := by
  simp [offsetQ,offset,thermal_real]

def halfSeries (B m : ℚ) (n : ℕ) :=
  -(∑ i ∈ Finset.range n, (-offsetQ B m)^(i+1)/((i:ℚ)+1))/2

theorem series_real (B m : ℚ) (n : ℕ) :
    (halfSeries B m n:ℝ) =
      -(∑ i ∈ Finset.range n, (-offset B m)^(i+1)/((i:ℝ)+1))/2 := by
  simp [halfSeries,offset_real]

theorem series_error {B m : ℚ} (h : 1 ≤ (B:ℝ)) (hm : (m:ℝ) ∈ Icc (0:ℝ) (1/4)) (n : ℕ) :
    |signal B m / 2 - halfSeries B m n| ≤ (1/2:ℝ)^n / 32 := by
  obtain ⟨a,b⟩ := offset_range h hm
  have z : |-offset B m| ≤ 1/32 := by rwa [abs_neg,abs_of_nonneg a]
  have j : |-offset B m| < 1 := z.trans_lt (by norm_num)
  have r := Real.abs_log_sub_add_sum_range_le j n
  have u : |-offset B m|^(n+1)/(1-|-offset B m|) ≤ (1/2:ℝ)^n/16 := by
    rw [div_le_iff₀ (sub_pos.mpr j),pow_succ]
    have e := pow_le_pow_left₀ (abs_nonneg _) (z.trans (by norm_num : (1/32:ℝ) ≤ 1/2)) n
    have t := mul_le_mul e z (abs_nonneg _) (by positivity)
    linarith only [t,mul_le_mul_of_nonneg_left z (show 0 ≤ (1/2:ℝ)^n by positivity),
      show 0 ≤ (1/2:ℝ)^n by positivity]
  rw [series_real,offset_signal h]
  obtain ⟨k,l⟩ := abs_le.mp (r.trans u)
  exact abs_le.mpr (by constructor <;> linarith only [k,l])

end Noise

section Enclosure

variable {B T : ℚ} {n : ℕ} {p : ℚ × ℚ}

theorem center_error (h : 1 ≤ (B:ℝ)) (hT : 1 < (T:ℝ)) (w : Bracket B T n p) :
    |noiseLimit B T - halfSeries B p.1 n| ≤ (1/2:ℝ)^n / 16 := by
  have u := (critical_range hT).2.le.trans (clock_box _).2
  have k := cutoff_bounds h hT
  have a : cutoff B T ∈ Icc (0:ℝ) (1/4) := ⟨k.1,k.2.trans u⟩
  have b : (p.1 : ℝ) ∈ Icc (0:ℝ) (1/4) := ⟨Rat.cast_nonneg.mpr w.base,w.low.trans a.2⟩
  obtain ⟨e,j⟩ := abs_le.mp (series_error h b n)
  have v : (p.2:ℝ) - p.1 ≤ (criticalQ T : ℝ)/2^n := by exact_mod_cast w.width
  have s : (p.2:ℝ) - p.1 ≤ 1/4*(1/2:ℝ)^n := by
    rw [critical_real hT,div_eq_mul_one_div] at v
    rw [div_pow,one_pow]
    exact v.trans (mul_le_mul_of_nonneg_right u (by positivity))
  rw [noiseLimit,abs_le]
  constructor
  · linarith only [(increasing h).monotoneOn b a w.low,e,show 0 ≤ (1/2:ℝ)^n by positivity]
  linarith only [j,growth h b a w.low,s,w.high]

def grid (n : ℕ) : ℚ := 16*2^n

def roundBox (n : ℕ) (s : ℚ) :=
  let d := grid n
  let j := (⌊s*d⌋:ℚ)
  (max 0 ((j-1)/d),(j+2)/d)

theorem grid_pos (n : ℕ) : 0 < grid n := by unfold grid; positivity

theorem round_box {z : ℝ} (hz : 0 ≤ z) {s : ℚ}
    (h : |z-s| ≤ (1/2:ℝ)^n / 16) :
    let q := roundBox n s
    (q.1:ℝ) ≤ z ∧ z < (q.2:ℝ) ∧ q.2-q.1 ≤ 3/grid n := by
  let d := grid n
  let j : ℚ := ⌊s*d⌋
  have hd : 0 < d := grid_pos _
  have e : 0 < (d:ℝ) := Rat.cast_pos.mpr hd
  have t : (1/2:ℝ)^n / 16 = 1/(d:ℝ) := by
    simp only [d,grid,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,div_pow,one_pow]
    rw [div_div,mul_comm (2^n)]
  rw [t,abs_le] at h
  have u : (j:ℝ) ≤ (s:ℝ)*d := by
    have g : j ≤ s*d := Int.floor_le _
    exact_mod_cast g
  have v : (s:ℝ)*d < (j:ℝ)+1 := by
    have g : s*d < j+1 := Int.lt_floor_add_one _
    exact_mod_cast g
  change (↑(max 0 ((j-1)/d)) : ℝ) ≤ z ∧ z < (↑((j+2)/d) : ℝ) ∧
    (j+2)/d - max 0 ((j-1)/d) ≤ 3/d
  rw [Rat.cast_max,Rat.cast_zero,Rat.cast_div,Rat.cast_div,Rat.cast_add,Rat.cast_sub,
    Rat.cast_one,Rat.cast_ofNat,max_le_iff,div_le_iff₀ e,lt_div_iff₀ e]
  refine ⟨⟨hz,?_⟩,?_,?_⟩
  · have a := (div_le_iff₀ e).mp (show -1/(d:ℝ) ≤ z-s by rw [neg_div];exact h.1)
    linarith only [a,u]
  · have a := (le_div_iff₀ e).mp h.2
    linarith only [a,v]
  apply le_trans (sub_le_sub_left (le_max_right 0 ((j-1)/d)) _)
  rw [← sub_div,show j+2-(j-1) = 3 by ring]

def depth (e : ℚ) := (⌊1/e⌋₊ + 1).log2

theorem depth_width {e : ℚ} (he : 0 < e) : 3 / grid (depth e) < e := by
  have b : (1:ℚ)/e < (2:ℚ)^(depth e + 1) := by
    apply lt_trans (Nat.lt_floor_add_one _)
    unfold depth
    exact_mod_cast (Nat.lt_log2_self (n:=⌊1/e⌋₊ + 1))
  rw [div_lt_iff₀ he,pow_succ] at b
  rw [div_lt_iff₀ (grid_pos _),grid]
  linarith only [b]

end Enclosure

section Solve

structure Enclosure where
  levels : ℕ
  amplitude : ℚ × ℚ
  noise : ℚ × ℚ
  deriving Repr

/-- Both intervals have strict width below e. A finite noise threshold
exists for T > 1 only. -/
def solve (B T e : ℚ) : Option Enclosure :=
  if 1 ≤ B ∧ 1 < T ∧ 0 < e then
    let n := depth e
    let p := bracket B T n
    some ⟨n,p,roundBox n (halfSeries B p.1 n)⟩
  else none

variable {B T e : ℚ} {a : Enclosure}

structure Verified (B T e : ℚ) (a : Enclosure) : Prop where
  allowed : 1 ≤ (B:ℝ)
  long : 1 < (T:ℝ)
  positive : 0 < e
  count : a.levels = depth e
  certified : Bracket B T a.levels a.amplitude
  width : a.amplitude.2 - a.amplitude.1 < e
  lower : (a.noise.1:ℝ) ≤ noiseLimit B T
  upper : noiseLimit B T < (a.noise.2:ℝ)
  narrow : a.noise.2-a.noise.1 < e

theorem amplitude_width (h : 1 < (T:ℝ)) (he : 0 < e) {p : ℚ × ℚ}
    (w : Bracket B T (depth e) p) : p.2-p.1 < e := by
  have u := (critical_range h).2.le.trans (clock_box _).2
  have b : criticalQ T ≤ 1/4 := by
    rw [← critical_real h] at u
    rw [← Rat.cast_le (K:=ℝ)]
    push_cast
    exact u
  have c : 1/e < (2:ℚ)^(depth e + 1) := by
    apply lt_trans (Nat.lt_floor_add_one _)
    unfold depth
    exact_mod_cast (Nat.lt_log2_self (n:=⌊1/e⌋₊ + 1))
  rw [div_lt_iff₀ he,pow_succ] at c
  refine w.width.trans_lt ((div_lt_iff₀ (by positivity)).mpr ?_)
  linarith only [b,c]

theorem available :
    (∃ a, solve B T e = some a) ↔ 1 ≤ B ∧ 1 < T ∧ 0 < e := by
  rw [solve]
  split <;> simp_all

theorem verify (out : solve B T e = some a) : Verified B T e a := by
  rw [solve] at out
  split at out
  next v =>
    have h : 1 ≤ (B:ℝ) := by exact_mod_cast v.1
    have u : 1 < (T:ℝ) := by exact_mod_cast v.2.1
    have b := bracket_correct h u (depth e)
    obtain ⟨j,k,l⟩ := round_box (noise_positive h u).le (center_error h u b)
    rw [← Option.some.inj out]
    exact ⟨h,u,v.2.2,rfl,b,amplitude_width u v.2.2 b,j,k,l.trans_lt (depth_width v.2.2)⟩
  contradiction

theorem solve_cut (out : solve B T e = some a) {η : ℝ} (he : 0 ≤ η) :
    (η ≤ a.noise.1 → ∀ t ∈ Icc 0 (T:ℝ), cost B T η t ≤ cost B T η T) ∧
    ((a.noise.2:ℝ) ≤ η → ∃ t ∈ Icc 0 (T:ℝ), cost B T η T < cost B T η t) := by
  have s := verify out
  have h := noise_iff s.allowed s.long he
  refine ⟨fun u => h.mpr (u.trans s.lower),fun v => ?_⟩
  have g := mt h.mp (not_le.mpr (s.upper.trans_le v))
  push_neg at g
  exact g

theorem solve_resolves (out : solve B T e = some a) {η : ℝ}
    (gap : (e:ℝ) ≤ |η - noiseLimit B T|) :
    η ≤ a.noise.1 ∨ (a.noise.2:ℝ) ≤ η := by
  have u := verify out
  have v : (a.noise.2:ℝ) - a.noise.1 < e := by exact_mod_cast u.narrow
  rcases le_total η (noiseLimit B T) with k|k
  · rw [abs_of_nonpos (sub_nonpos.mpr k)] at gap
    exact .inl (by linarith only [gap,u.upper,v])
  rw [abs_of_nonneg (sub_nonneg.mpr k)] at gap
  exact .inr (by linarith only [gap,u.lower,v])

end Solve

end Kasumi.Onset.Power.Decision

#print axioms Kasumi.Onset.Power.Decision.bracket_start
#print axioms Kasumi.Onset.Power.Decision.bracket_step
#print axioms Kasumi.Onset.Power.Decision.bracket_correct
#print axioms Kasumi.Onset.Power.Decision.bracket_outcomes
#print axioms Kasumi.Onset.Power.Decision.floor
#print axioms Kasumi.Onset.Power.Decision.offset_range
#print axioms Kasumi.Onset.Power.Decision.offset_signal
#print axioms Kasumi.Onset.Power.Decision.growth
#print axioms Kasumi.Onset.Power.Decision.offset_real
#print axioms Kasumi.Onset.Power.Decision.series_real
#print axioms Kasumi.Onset.Power.Decision.series_error
#print axioms Kasumi.Onset.Power.Decision.center_error
#print axioms Kasumi.Onset.Power.Decision.grid_pos
#print axioms Kasumi.Onset.Power.Decision.round_box
#print axioms Kasumi.Onset.Power.Decision.depth_width
#print axioms Kasumi.Onset.Power.Decision.amplitude_width
#print axioms Kasumi.Onset.Power.Decision.available
#print axioms Kasumi.Onset.Power.Decision.verify
#print axioms Kasumi.Onset.Power.Decision.solve_cut
#print axioms Kasumi.Onset.Power.Decision.solve_resolves
