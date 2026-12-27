import HybridSharpTransfer
import HybridSharpNear

/-! Rational schedules retain the sharp constant even for nondegenerate bands. Transfer both the time-specific and global estimates to excess over the pressure radius. -/
noncomputable section
namespace Kasumi.HybridSharp
open BuriedFV PressureBox InstrumentReview

variable {n : ℕ} {y : ℝ}

theorem near_quotient (hn : 1≤n) (hy : y < cap*|stepDiff n|) :
    ∃ l v : ℚ, 1<l ∧ l<v ∧ y < (↑(fee (gauge l v) n / costAt (gauge l v) n):ℝ) := by
  have hd := abs_pos.mpr (difference_ne hn)
  have hh := (div_lt_iff₀ hd).mpr hy
  let ε := min 1 (cap-y/|stepDiff n|)
  have he : 0<ε := lt_min one_pos (sub_pos.mpr hh)
  have hu : ε≤1 := min_le_left _ _
  obtain ⟨l,v,hl,hv,ok,ht⟩ := gauge_limit he hu
  refine ⟨l,v,hl,hv,?_⟩
  rw [(rational_sharp (gauge l v) ok (gauge_positive hl) hn).2.mpr (gauge_member l v)]
  apply (div_lt_iff₀ hd).mp
  linarith only [ht,show ε≤cap-y/|stepDiff n| from min_le_right _ _]

theorem rational_best (hn : 1≤n) (y : ℝ) :
    (∀ q : QInput, validInput q=true → 0<q.steps.sum → q.lo<q.hi →
      (↑(fee q n / costAt q n):ℝ) ≤ y) ↔ cap*|stepDiff n| ≤ y := by
  constructor
  · intro h
    by_contra! hy
    obtain ⟨l,v,hl,hv,he⟩ := near_quotient hn hy
    exact not_le.mpr he (h (gauge l v) (gauge_valid hl hv.le) (gauge_positive hl) hv)
  intro h q hq ht _
  exact (rational_cap q hq ht hn).trans h

theorem charge_transfer {r l f d c : ℝ} (hl : l≤r) (h₀ : 0≤c) (h₁ : c≤1) (he : f≤c*d) :
    max r (l+f)-r ≤ c*(max r (l+d)-r) := by
  have h₁' := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hl)
  rcases le_total (l+f) r with h|h
  · rw [max_eq_left h,sub_self]
    exact mul_nonneg h₀ (sub_nonneg.mpr (le_max_left _ _))
  rw [max_eq_right h]
  linarith only [h₁',he,mul_le_mul_of_nonneg_left (le_max_right r (l+d)) h₀]

theorem ratio_small (hn : 1≤n) : cap * |stepDiff n| ≤ 1 := by
  exact (mul_le_mul cap_small.le (diff_bound hn) (abs_nonneg _) (by norm_num)).trans (by norm_num)

def charge (u : Receipt) : ℝ := (u.bound:ℝ) - u.exactRisk

theorem same_charge_bound (q : QInput) (P : List (Span ℚ)) (a b : ℚ)
    (i : Issuable q P a b) (ht : 0<q.steps.sum) (c : ℝ) (h₀ : 0≤c) (h₁ : c≤1)
    (he : (↑(fee q n / costAt q n):ℝ) ≤ c) :
    charge (smallerReceipt q P a b n) ≤ c * charge (receipt q P a b n) := by
  have hc := (solver_cost q P a b i n).2.1
  have hu := scaled q i.valid ht c he
  simp only [charge,smallerReceipt,receipt,issue,Rat.cast_max,Rat.cast_add]
  exact charge_transfer (Rat.cast_le.mpr hc) h₀ h₁ hu

theorem same_order (q : QInput) (P : List (Span ℚ)) (a b : ℚ)
    (i : Issuable q P a b) (ht : 0<q.steps.sum) (hn : 1≤n) :
    charge (smallerReceipt q P a b n) ≤ cap*|stepDiff n| * charge (receipt q P a b n) :=
  same_charge_bound _ _ _ _ i ht _ (mul_nonneg cap_pos.le (abs_nonneg _)) (ratio_small hn)
    (rational_cap q i.valid ht hn)

theorem same_time (q : QInput) (P : List (Span ℚ)) (a b : ℚ)
    (i : Issuable q P a b) (ht : 0<q.steps.sum) (hn : 1≤n) :
    let t := (increments (asRange q i.valid) (qSteps q)).sum
    charge (smallerReceipt q P a b n) ≤ t*|stepDiff n| * charge (receipt q P a b n) := by
  have w := qSchedule q i.valid
  exact same_charge_bound _ _ _ _ i ht _
    (mul_nonneg (List.sum_nonneg (small_increments w).nonneg) (abs_nonneg _))
    ((mul_le_mul_of_nonneg_right (schedule_max w).1 (abs_nonneg _)).trans (ratio_small hn))
    (rational_sharp q i.valid ht hn).1

end Kasumi.HybridSharp
#print axioms Kasumi.HybridSharp.near_quotient
#print axioms Kasumi.HybridSharp.rational_best
#print axioms Kasumi.HybridSharp.charge_transfer
#print axioms Kasumi.HybridSharp.ratio_small
#print axioms Kasumi.HybridSharp.same_charge_bound
#print axioms Kasumi.HybridSharp.same_order
#print axioms Kasumi.HybridSharp.same_time
