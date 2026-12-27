import BuriedFVRational

/-! A smaller pair of constant endpoint coefficients for the original local rational family.
This independent extension reads existing modules. No original proof file is changed. -/
noncomputable section
namespace Kasumi.InstrumentReview
open BuriedFV

def stepDiff (n : ℕ) := c (n+2) - c (n+1)
def endpoint (n : ℕ) (z : ℝ) := c (n+1) + z * stepDiff n
def bot (n : ℕ) (z : ℝ) := min (c (n+1)) (endpoint n z)
def top (n : ℕ) (z : ℝ) := max (c (n+1)) (endpoint n z)

theorem diff_rule (n : ℕ) :
    (n : ℝ)*(n+3) * stepDiff (n+1) = -2 * (n+1:ℝ) * stepDiff n := by
  induction n with
  | zero => norm_num [stepDiff,c]
  | succ n ih =>
    have h := c_recur (n+1)
    unfold stepDiff at ih ⊢
    push_cast at h ⊢
    linear_combination ((n:ℝ)+1)*h - ih

variable {n : ℕ} {x z s t : ℝ}

theorem signed_ratio (hn : 1 ≤ n) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ stepDiff (n+1) = -r * stepDiff n := by
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh : 0 < (n:ℝ)*(n+3) := by positivity
  refine ⟨2*(n+1:ℝ)/((n:ℝ)*(n+3)), by positivity, ?_, ?_⟩
  · apply (div_le_iff₀ hh).mpr
    linarith only [mul_nonneg (sub_nonneg.mpr hp) (show (0:ℝ) ≤ n+2 by positivity)]
  rw [← neg_div,div_mul_eq_mul_div,eq_div_iff hh.ne']
  linarith only [diff_rule n]

theorem diff_bound {n : ℕ} (hn : 1 ≤ n) : |stepDiff n| ≤ 2/3 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [stepDiff,c,abs_of_nonneg (show (0:ℝ) ≤ 2/3 by norm_num)]
  | succ n h ih =>
    obtain ⟨r,hr,hu,he⟩ := signed_ratio h
    rw [he,abs_mul,abs_neg,abs_of_nonneg hr]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans ih

theorem coefficient_limits (n : ℕ) (hz : 0 ≤ z) (hu : z ≤ 1) :
    0 ≤ bot n z ∧ bot n z ≤ top n z ∧ top n z ≤ 1 := by
  have a := c_bounds (n+1)
  have b := c_bounds (n+2)
  have t := sub_nonneg.mpr hu
  refine ⟨le_min a.1 ?_, (min_le_left _ _).trans (le_max_left _ _), max_le a.2 ?_⟩ <;>
    unfold endpoint stepDiff
  · linarith only [mul_nonneg t a.1,mul_nonneg hz b.1]
  linarith only [mul_le_mul_of_nonneg_left a.2 t,mul_le_mul_of_nonneg_left b.2 hz]

theorem coefficient_width (n : ℕ) (hz : 0 ≤ z) :
    top n z - bot n z = z*|stepDiff n| := by
  unfold top bot
  rw [max_sub_min_eq_abs,endpoint,add_sub_cancel_left,abs_mul,abs_of_nonneg hz]

theorem coefficient_inside (n : ℕ) (ht : 0 ≤ t) (hz : t ≤ z) :
    bot n z ≤ endpoint n t ∧ endpoint n t ≤ top n z := by
  unfold bot top endpoint
  rcases le_total 0 (stepDiff n) with h | h
  · exact ⟨(min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg ht h)),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hz h)).trans (le_max_right _ _)⟩
  exact ⟨(min_le_right _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right hz h)),
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht h)).trans (le_max_left _ _)⟩

theorem local_mono (n : ℕ) (hx : 0 ≤ x) (hs : s ≤ t) :
    rational n s x ≤ rational n t x := by
  apply div_le_div_of_nonneg_right _ (show 0 ≤ 1+x by positivity)
  unfold numerator
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hs (pow_nonneg hx (n+1)))

theorem local_width (n : ℕ) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    (1+x)*(rational n (top n z) x - rational n (bot n z) x) =
      z * |stepDiff n| * x^(n+1) := by
  rw [rational,rational,←sub_div]
  have h : 1+x ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ h, numerator,numerator,add_sub_add_left_eq_sub,←sub_mul,
    coefficient_width n hz]

theorem local_nested (hn : 1 ≤ n) (hx : 0 ≤ x) (hz : x ≤ z) (hu : z ≤ 1) :
    rational n (bot n z) x ≤ rational (n+1) (bot (n+1) z) x ∧
    rational (n+1) (top (n+1) z) x ≤ rational n (top n z) x := by
  obtain ⟨r,hr,hr',he⟩ := signed_ratio hn
  have hz' := hx.trans hz
  have h0 : 0 ≤ 1-z*r := sub_nonneg.mpr ((mul_le_of_le_one_right hz' hr').trans hu)
  have h1 : 1-z*r ≤ 1 := sub_le_self _ (mul_nonneg hz' hr)
  have h2 : x*(1-z*r) ≤ z := (mul_le_of_le_one_right hx h1).trans hz
  have h3 : rational (n+1) (c (n+2)) x = rational n (endpoint n x) x := by
    unfold rational numerator
    congr 1
    rw [poly,pow_succ _ (n+1)]
    unfold endpoint stepDiff
    ring
  have h4 : rational (n+1) (endpoint (n+1) z) x =
      rational n (endpoint n (x*(1-z*r))) x := by
    unfold rational numerator
    congr 1
    rw [poly,pow_succ _ (n+1),endpoint,he]
    unfold endpoint stepDiff
    ring
  obtain ⟨a,b⟩ := coefficient_inside n hx hz
  obtain ⟨u,v⟩ := coefficient_inside n (mul_nonneg hx h0) h2
  unfold bot top
  rcases le_total (c (n+2)) (endpoint (n+1) z) with e|e
  · rw [min_eq_left e,max_eq_right e,h3,h4]
    exact ⟨local_mono n hx a,local_mono n hx v⟩
  rw [min_eq_right e,max_eq_left e,h4,h3]
  exact ⟨local_mono n hx u,local_mono n hx b⟩

theorem local_inside (hn : 1 ≤ n) (hx : 0 ≤ x) (hz : x ≤ z) (hu : z < 1) :
    rational n (bot n z) x ≤ decay x ∧ decay x ≤ rational n (top n z) x := by
  have nested_many (k : ℕ) :
      rational n (bot n z) x ≤ rational (n+k) (bot (n+k) z) x ∧
      rational (n+k) (top (n+k) z) x ≤ rational n (top n z) x := by
    induction k with
    | zero => exact ⟨le_rfl,le_rfl⟩
    | succ k ih =>
      have hh := local_nested (n:=n+k) (by omega) hx hz hu.le
      exact ⟨ih.1.trans hh.1,hh.2.trans ih.2⟩
  have both (ε : ℝ) (he : 0 < ε) :
      rational n (bot n z) x ≤ decay x + ε ∧ decay x ≤ rational n (top n z) x + ε := by
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one he (hz.trans_lt hu)
    have small := (rational_width (n+k) hx).2.trans
      ((pow_le_pow_of_le_one hx (hz.trans hu.le) (show k ≤ n+k+1 by omega)).trans hk.le)
    obtain ⟨a,b⟩ := nested_many k
    obtain ⟨p,q,r⟩ := coefficient_limits (n+k) (hx.trans hz) hu.le
    have aa := a.trans (local_mono _ hx (q.trans r))
    have bb := (local_mono _ hx (p.trans q)).trans b
    obtain ⟨l,u⟩ := rational_bounds (n+k) hx
    constructor <;> linarith only [aa,bb,l,u,small]
  exact ⟨le_of_forall_pos_le_add (fun ε he => (both ε he).1),
    le_of_forall_pos_le_add (fun ε he => (both ε he).2)⟩

end Kasumi.InstrumentReview
#print axioms Kasumi.InstrumentReview.diff_rule
#print axioms Kasumi.InstrumentReview.signed_ratio
#print axioms Kasumi.InstrumentReview.diff_bound
#print axioms Kasumi.InstrumentReview.coefficient_limits
#print axioms Kasumi.InstrumentReview.coefficient_width
#print axioms Kasumi.InstrumentReview.coefficient_inside
#print axioms Kasumi.InstrumentReview.local_mono
#print axioms Kasumi.InstrumentReview.local_width
#print axioms Kasumi.InstrumentReview.local_nested
#print axioms Kasumi.InstrumentReview.local_inside
