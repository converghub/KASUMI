import ConditionPolyTargets
import ConditionPairRange

/-! The inverse image of one calibrated polynomial can be any prescribed finite union of disjoint rational intervals, including isolated points. The proof uses the signs of quadratic factors. -/
namespace Kasumi.Condition
open Buried Buried.Hermite PressureScan

variable {U V : List (ℚ × ℚ)} {b : ℚ × ℚ} {x z d : ℝ}

def Spread (U : List (ℚ × ℚ)) :=
  (∀ b∈U, 0≤b.1 ∧ b.1≤b.2 ∧ b.2≤9) ∧ U.Pairwise fun s t => s.2<t.1

def Member (U : List (ℚ × ℚ)) (z : ℝ) := ∃ b∈U, z∈Set.Icc (b.1:ℝ) (b.2:ℝ)

noncomputable def segment (b : ℚ × ℚ) (z : ℝ) := (z-b.1)*(z-b.2)

noncomputable def signProduct (z : ℝ) : List (ℚ × ℚ) → ℝ
  | [] => 1
  | b::U => segment b z*signProduct z U

theorem inside_range (h : Spread U) (hm : Member U z) : z∈Set.Icc (0:ℝ) 9 := by
  obtain ⟨b,hb,hh⟩ := hm
  obtain ⟨hl,_,hu⟩ := h.1 b hb
  exact ⟨(show (0:ℝ)≤b.1 by exact_mod_cast hl).trans hh.1,
    hh.2.trans (show (b.2:ℝ)≤9 by exact_mod_cast hu)⟩

theorem in_segment (hv : b.1≤b.2) :
    segment b z≤0 ↔ z∈Set.Icc (b.1:ℝ) (b.2:ℝ) := by
  have hr : (b.1:ℝ)≤b.2 := by exact_mod_cast hv
  constructor
  · intro h
    rcases mul_nonpos_iff.mp h with h₁|h₁
    · exact ⟨sub_nonneg.mp h₁.1,sub_nonpos.mp h₁.2⟩
    exact ⟨hr.trans (sub_nonneg.mp h₁.2),(sub_nonpos.mp h₁.1).trans hr⟩
  intro h
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.1) (sub_nonpos.mpr h.2)

theorem spread_tail (h : Spread (b::U)) : Spread U :=
  ⟨fun _ h₀ => h.1 _ (List.mem_cons_of_mem _ h₀),(List.pairwise_cons.mp h.2).2⟩

theorem pattern_sign (h : Spread U) : signProduct z U≤0 ↔ Member U z := by
  induction U with
  | nil => simp [Member,signProduct]
  | cons b U ih =>
    specialize ih (spread_tail h)
    have hm : Member (b::U) z ↔ z∈Set.Icc (b.1:ℝ) (b.2:ℝ) ∨ Member U z := by
      simp [Member]
    rw [hm,signProduct]
    have h₀ := in_segment (z:=z) (h.1 _ List.mem_cons_self).2.1
    by_cases hz : z∈Set.Icc (b.1:ℝ) (b.2:ℝ)
    · have hn : ¬Member U z := by
        rintro ⟨c,hc,hz'⟩
        have ht : (b.2:ℝ)<c.1 := by exact_mod_cast (List.pairwise_cons.mp h.2).1 c hc
        exact (ht.trans_le hz'.1).not_le hz.2
      have hp := lt_of_not_ge (hn ∘ ih.mp)
      exact iff_of_true (mul_nonpos_of_nonpos_of_nonneg (h₀.mpr hz) hp.le) (Or.inl hz)
    have hp := lt_of_not_ge (hz ∘ h₀.mp)
    rw [mul_nonpos_iff,or_iff_right hz]
    simp [hp.le,not_le.mpr hp,ih]

theorem pattern_bound (h : Spread U) (hz : z∈Set.Icc (0:ℝ) 9) :
    |signProduct z U|≤(81:ℝ)^U.length := by
  have hb (y : ℚ) (h₁ : 0≤y) (h₂ : y≤9) : |z-y|≤9 := by
    have h₃ : (0:ℝ)≤y := by exact_mod_cast h₁
    have h₄ : (y:ℝ)≤9 := by exact_mod_cast h₂
    rw [abs_le]
    constructor <;> linarith only [hz.1,hz.2,h₃,h₄]
  induction U with
  | nil => simp [signProduct]
  | cons b U ih =>
    obtain ⟨hl,hm,hu⟩ := h.1 b List.mem_cons_self
    rw [signProduct,abs_mul,segment,abs_mul,List.length_cons,pow_succ']
    have hh := mul_le_mul (hb _ hl (hm.trans hu)) (hb _ (hl.trans hm) hu)
      (abs_nonneg _) (by norm_num)
    norm_num at hh
    exact mul_le_mul hh (ih (spread_tail h)) (abs_nonneg _) (by norm_num)

end Kasumi.Condition
#print axioms Kasumi.Condition.inside_range
#print axioms Kasumi.Condition.in_segment
#print axioms Kasumi.Condition.spread_tail
#print axioms Kasumi.Condition.pattern_sign
#print axioms Kasumi.Condition.pattern_bound
