import HybridSharpPhysical

/-! Exact rational energy widths attain the fixed-grid bound exactly when the physical step list has a single nonzero entry. -/
noncomputable section
namespace Kasumi.HybridSharp
open BuriedFV PressureBox InstrumentReview

variable {n : ℕ}

theorem quotient (q : QInput) (hv : validInput q=true) (n : ℕ) :
    ↑(fee q n / costAt q n) =
      share n (increments (asRange q hv) (qSteps q)) := by
  have hp := div_pos (mul_pos (show (0:ℝ)<q.count by exact_mod_cast qCount q hv)
    (available_pos (asRange q hv))) (by norm_num : (0:ℝ)<2)
  rw [Rat.cast_div,fee_cast q hv,width_cast q hv,mesh_cast q hv,share,whole]
  exact mul_div_mul_left _ _ hp.ne'

theorem pos_steps (q : QInput) (ht : 0<q.steps.sum) : 0<(qSteps q).sum := by
  rw [←qSteps_sum]
  exact_mod_cast ht

theorem rational_sharp (q : QInput) (hv : validInput q=true) (ht : 0<q.steps.sum)
    (hn : 1≤n) :
    let t := (increments (asRange q hv) (qSteps q)).sum
    (↑(fee q n / costAt q n) : ℝ) ≤ t * |stepDiff n| ∧
      ((↑(fee q n / costAt q n) : ℝ) = t * |stepDiff n| ↔ q.steps.sum∈q.steps) := by
  have e : (qSteps q).sum∈qSteps q ↔ q.steps.sum∈q.steps := by
    rw [←qSteps_sum]
    rw [qSteps,List.mem_map]
    constructor
    · rintro ⟨x,hx,h⟩
      exact (show x=q.steps.sum by exact_mod_cast h) ▸ hx
    exact fun h => ⟨q.steps.sum,h,rfl⟩
  rw [quotient q hv,←e]
  exact physical_ratio (qSchedule q hv) (pos_steps q ht) hn

theorem rational_cap (q : QInput) (hv : validInput q=true) (ht : 0<q.steps.sum)
    (hn : 1≤n) :
    (↑(fee q n / costAt q n) : ℝ) ≤ cap * |stepDiff n| := by
  rw [quotient q hv]
  exact (physical_upper (qSchedule q hv) (pos_steps q ht) hn).1

theorem rational_strict (q : QInput) (hv : validInput q=true) (ht : 0<q.steps.sum)
    (hn : 1≤n) (hh : q.lo<q.hi) :
    (↑(fee q n / costAt q n) : ℝ) < cap * |stepDiff n| := by
  rw [quotient q hv]
  obtain ⟨hl,he⟩ := physical_upper (qSchedule q hv) (pos_steps q ht) hn
  refine hl.lt_of_ne (fun h => hh.ne' ?_)
  have e := (he.mp h).2.2.2
  change (q.hi:ℝ)=q.lo at e
  exact_mod_cast e

theorem old_positive (q : QInput) (hv : validInput q=true) (ht : 0<q.steps.sum)
    (n : ℕ) : 0<costAt q n := by
  obtain ⟨hp,hl,_⟩ := envelope_bounds q hv n
  exact (le_trans (mul_nonneg (by norm_num) hp) hl).lt_of_ne
    (fun h => ht.ne' ((clock_exact q hv n).mp h.symm))

theorem scaled (q : QInput) (hv : validInput q=true) (ht : 0<q.steps.sum)
    (l : ℝ) (h : (↑(fee q n / costAt q n) : ℝ) ≤ l) :
    (fee q n:ℝ) ≤ l * costAt q n := by
  rw [Rat.cast_div,div_le_iff₀ (show (0:ℝ)<costAt q n by exact_mod_cast old_positive q hv ht n)] at h
  exact h

end Kasumi.HybridSharp
#print axioms Kasumi.HybridSharp.quotient
#print axioms Kasumi.HybridSharp.pos_steps
#print axioms Kasumi.HybridSharp.rational_sharp
#print axioms Kasumi.HybridSharp.rational_cap
#print axioms Kasumi.HybridSharp.rational_strict
#print axioms Kasumi.HybridSharp.old_positive
#print axioms Kasumi.HybridSharp.scaled
