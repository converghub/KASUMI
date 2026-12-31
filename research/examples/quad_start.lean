import drive

/-! Compression scale from rational data. Four preliminary bisections at all signal sizes. -/
noncomputable section

namespace Kasumi.Drive.Refinement
open Set Metric

/-- A one-bit upper enclosure for the positive n-th root.
No large powers of a non-dyadic mantissa are taken. -/
def exponent (a : ℚ) (n : ℕ) := (⌊a⌋₊).log2 / n

def roof (a : ℚ) (n : ℕ) : ℚ :=
  if 1 ≤ a then 2^(exponent a n + 1) else (2^exponent a⁻¹ n)⁻¹

theorem span_exponent {a : ℚ} {n : ℕ} (ha : 1 ≤ a) (hn : 0 < n) :
    (2^exponent a n : ℚ)^n ≤ a ∧ a < 2^n * (2^exponent a n : ℚ)^n := by
  have h : ⌊a⌋₊ ≠ 0 := (Nat.floor_pos.mpr ha).ne'
  have z : (2:ℚ)^⌊a⌋₊.log2 ≤ a :=
    le_trans (by exact_mod_cast Nat.log2_self_le h : (2:ℚ)^⌊a⌋₊.log2 ≤ (⌊a⌋₊:ℚ))
      (Nat.floor_le (zero_le_one.trans ha))
  have u : a < (2:ℚ)^(⌊a⌋₊.log2+1) := by
    have g : ⌊a⌋₊ < 2^(⌊a⌋₊.log2+1) := (Nat.log2_lt h).mp (Nat.lt_succ_self _)
    simpa using Nat.lt_of_floor_lt (a:=a) g
  rw [← pow_mul,← pow_add]
  constructor
  · exact le_trans (pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self _ _)) z
  apply u.trans_le
  apply pow_le_pow_right₀ (by norm_num)
  have g : ⌊a⌋₊.log2 < (exponent a n+1)*n :=
    (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)
  rw [add_mul,one_mul,add_comm] at g
  exact g

theorem roof_pos (a : ℚ) (n : ℕ) : 0 < roof a n := by unfold roof; split <;> positivity

theorem roof_bounds {a : ℚ} {n : ℕ} (ha : 0 < a) (hn : 0 < n) :
    a ≤ roof a n ^ n ∧ roof a n ^ n ≤ 2^n * a := by
  unfold roof
  split
  next h =>
    have z := span_exponent h hn
    rw [pow_succ,mul_pow,mul_comm]
    exact ⟨z.2.le,mul_le_mul_of_nonneg_left z.1 (by positivity)⟩
  next h =>
    obtain ⟨l,u⟩ := span_exponent ((one_le_inv₀ ha).mpr (not_le.mp h).le) hn
    rw [inv_pow]
    constructor
    · exact le_inv_of_le_inv₀ (by positivity) l
    · rw [inv_le_iff_one_le_mul₀ (by positivity)]
      rw [inv_lt_iff_one_lt_mul₀ ha] at u
      linarith

end Kasumi.Drive.Refinement

namespace Kasumi.Drive.Refinement
open Set Metric

def cap (k d : ℚ) :=
  let a := d-1/2
  let b := min (3*a/4) (roof (3*a/2) 2)
  if 0 < k then min b (roof (9*a/(2*k)) 3) else b

variable {k d z : ℚ}

theorem cap_pos (k : ℚ) (hd : 1/2 < d) : 0 < cap k d := by
  have h := sub_pos.mpr hd
  have a := roof_pos (3*(d-1/2)/2) 2
  have b := roof_pos (9*(d-1/2)/(2*k)) 3
  unfold cap
  dsimp
  split <;> positivity

theorem cap_le (k d : ℚ) : cap k d ≤ 3*(d-1/2)/4 := by
  dsimp [cap]
  split
  · exact (min_le_left _ _).trans (min_le_left _ _)
  exact min_le_left _ _

theorem heat_ratio (hz : 0 ≤ z) :
    2*z^3/9 ≤ trialHeat (1+z) ∧ trialHeat (1+z) ≤ 16*z^3/27 := by
  have h : 0 < 9*(1+z)*((1+z)^2+2) := by positivity
  have a : 0 ≤ z^3*(3*z^2+7*z+5) := by positivity
  have b : 0 ≤ z^4*(5*z^2+6*z+4) := by positivity
  rw [trialHeat,le_div_iff₀ h,div_le_iff₀ h]
  constructor <;> linarith only [a,b]

theorem response_bounds (hk : 0 ≤ k) (hz : 0 ≤ z) :
    4*z/3 + 2*z^2/3 + 2*k*z^3/9 ≤ trial k (1+z) - 1/2 ∧
    trial k (1+z) - 1/2 ≤ 4*z/3 + 2*z^2/3 + 16*k*z^3/27 := by
  have h := heat_ratio hz
  rw [trial]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h.1 hk]
  linarith only [mul_le_mul_of_nonneg_left h.2 hk]

theorem parts (hk : 0 ≤ k) (hd : 1/2 < d) :
    let v := cap k d
    let a := d-1/2
    (4*v/3 ≤ a ∧ 2*v^2/3 ≤ 4*a ∧ 2*k*v^3/9 ≤ 8*a) ∧
    (a ≤ 4*v/3 ∨ a ≤ 2*v^2/3 ∨ a ≤ 2*k*v^3/9) := by
  intro v a
  have ha : 0 < a := sub_pos.mpr hd
  have hv : 0 < v := cap_pos k hd
  have b := roof_bounds (by positivity : 0 < 3*a/2) (by decide : 0 < 2)
  let w := roof (3*a/2) 2
  let t := roof (9*a/(2*k)) 3
  have vdef : v = if 0 < k then min (min (3*a/4) w) t else min (3*a/4) w := rfl
  have left : v ≤ min (3*a/4) w := by rw [vdef]; split; exact min_le_left _ _; exact le_rfl
  have g : 2*v^2/3 ≤ 4*a := by
    have h := pow_le_pow_left₀ hv.le (left.trans (min_le_right _ _)) 2
    linarith only [h,b.2]
  have j : v = min (3*a/4) w → a ≤ 4*v/3 ∨ a ≤ 2*v^2/3 ∨ a ≤ 2*k*v^3/9 := by
    intro e
    rcases le_total (3*a/4) w with h|h
    · rw [min_eq_left h] at e
      left; linarith
    rw [min_eq_right h] at e
    right; left; rw [e]; exact (by dsimp [w]; linarith only [b.1])
  refine ⟨⟨by linarith only [left.trans (min_le_left _ _)],g,?_⟩,?_⟩
  · rcases hk.eq_or_lt with h|h
    · rw [← h]; linarith
    have e := (roof_bounds (by positivity : 0 < 9*a/(2*k)) (by decide : 0 < 3)).2
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at e
    have l : v ≤ t := by rw [vdef,if_pos h]; exact min_le_right _ _
    have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le l 3) h.le
    dsimp [t] at u
    linarith only [e,u]
  by_cases h : 0 < k
  · rw [if_pos h] at vdef
    rcases le_total (min (3*a/4) w) t with l|l
    · exact j (vdef.trans (min_eq_left l))
    have e := (roof_bounds (by positivity : 0 < 9*a/(2*k)) (by decide : 0 < 3)).1
    rw [div_le_iff₀ (by positivity)] at e
    right; right
    rw [vdef,min_eq_right l]
    dsimp [t]
    linarith only [e]
  exact j (vdef.trans (if_neg h))

end Kasumi.Drive.Refinement

namespace Kasumi.Drive.Refinement
open Set Metric

variable {k d : ℚ}

theorem checked (hk : 0 ≤ k) (hd : 1/2 < d) :
    trial k (1+cap k d/4) < d ∧ d ≤ trial k (1+cap k d) := by
  have hv := cap_pos k hd
  obtain ⟨⟨a,b,c⟩,e⟩ := parts hk hd
  have h := (response_bounds hk (by positivity : 0 ≤ cap k d /4)).2
  have u := (response_bounds hk hv.le).1
  constructor
  · linarith only [a,b,c,h,hd]
  have l := mul_nonneg hk (pow_nonneg hv.le 3)
  have p := sq_nonneg (cap k d)
  rcases e with e|e|e <;> linarith only [u,hv,l,p,e]

def bracket (k d : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1+cap k d/4,1+cap k d)
  | n+1 => halve k d (bracket k d n)

theorem root_spec (hk : 0 ≤ k) (hd : 1/2 < d) :
    1 < recover k d ∧ response k (recover k d) = d :=
  recover_spec (Rat.cast_nonneg.mpr hk) (by simpa using (Rat.cast_lt (K:=ℝ)).mpr hd)

theorem bracketed (hk : 0 ≤ k) (hd : 1/2 < d) (n : ℕ) :
    Brackets (recover k d) (bracket k d n) := by
  induction n with
  | succ i h => exact halve_preserves hk h
  | zero =>
    have hr := root_spec hk hd
    have m := strict ((Rat.cast_nonneg (K:=ℝ)).mpr hk)
    have hv := cap_pos k hd
    have a : (1:ℝ) ≤ ((1+cap k d/4:ℚ):ℝ) := Rat.cast_one.symm.le.trans
      (Rat.cast_le.mpr (by linarith))
    have b : (1:ℝ) ≤ ((1+cap k d:ℚ):ℝ) := Rat.cast_one.symm.le.trans
      (Rat.cast_le.mpr (by linarith))
    rw [bracket]
    refine ⟨a,(m.le_iff_le a hr.1.le).mp ?_,(m.le_iff_le hr.1.le b).mp ?_⟩
    · rw [hr.2,← trial_cast]
      exact Rat.cast_le.mpr (checked hk hd).1.le
    rw [hr.2,← trial_cast]
    exact Rat.cast_le.mpr (checked hk hd).2

theorem width (k d : ℚ) (n : ℕ) :
    (bracket k d n).2 - (bracket k d n).1 = (3*cap k d/4)/2^n := by
  induction n with
  | zero => simp [bracket]; ring
  | succ i h => rw [bracket,halve_width,h,pow_succ]; ring

theorem cap_bounds (hk : 0 ≤ k) (hd : 1/2 < d) :
    (cap k d:ℝ)/4 ≤ recover k d - 1 ∧ recover k d - 1 ≤ (cap k d:ℝ) := by
  have h := bracketed hk hd 0
  have a := h.low
  have b := h.high
  simp [bracket] at a b
  constructor <;> linarith

theorem warmup (hk : 0 ≤ k) (hd : 1/2 < d) :
    recover k d ≤ ((bracket k d 4).2:ℝ) ∧
    ((bracket k d 4).2:ℝ) - recover k d ≤ (recover k d-1)/4 := by
  have h := bracketed hk hd 4
  have w := congrArg (fun a : ℚ => (a:ℝ)) (width k d 4)
  push_cast at w
  exact ⟨h.high,by linarith [h.low,(cap_bounds hk hd).1,(root_spec hk hd).1]⟩

end Kasumi.Drive.Refinement

end

#print axioms Kasumi.Drive.Refinement.span_exponent
#print axioms Kasumi.Drive.Refinement.roof_pos
#print axioms Kasumi.Drive.Refinement.roof_bounds
#print axioms Kasumi.Drive.Refinement.cap_pos
#print axioms Kasumi.Drive.Refinement.cap_le
#print axioms Kasumi.Drive.Refinement.heat_ratio
#print axioms Kasumi.Drive.Refinement.response_bounds
#print axioms Kasumi.Drive.Refinement.parts
#print axioms Kasumi.Drive.Refinement.checked
#print axioms Kasumi.Drive.Refinement.root_spec
#print axioms Kasumi.Drive.Refinement.bracketed
#print axioms Kasumi.Drive.Refinement.width
#print axioms Kasumi.Drive.Refinement.cap_bounds
#print axioms Kasumi.Drive.Refinement.warmup
