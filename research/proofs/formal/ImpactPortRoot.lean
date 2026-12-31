import ImpactPortSwitch

/-! Rigorous enclosure to nine decimal places and exact sign classification of the first unresolved step. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

variable {u h T B x y a b γ κ ν k : ℝ} {R L : ℝ → ℝ} {w : ℕ → ℝ} {n m j : ℕ}

def lo : ℝ := 353092495/1000000000
def hi : ℝ := 353092496/1000000000

theorem switch_low : switch lo < 0 := by
  have h := Real.exp_bound' (by norm_num [lo] : 0 ≤ 2*lo)
    (by norm_num [lo]) (by decide : 0 < 15)
  rw [switch,sub_neg]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by norm_num [lo])) ?_
  norm_num [lo,Finset.sum_range_succ,Nat.factorial_succ]

theorem switch_high : 0 < switch hi := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num [hi] : 0 ≤ 2*hi) 15
  rw [switch,sub_pos]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h (by norm_num [hi]))
  norm_num [hi,Finset.sum_range_succ,Nat.factorial_succ]

theorem switch_root : ∃ z ∈ Ioo lo hi, switch z = 0 :=
  intermediate_value_Ioo (by norm_num [lo,hi] : lo ≤ hi)
    (show ContinuousOn switch (Icc lo hi) from
      fun x _ => (switch_derivative x).continuousAt.continuousWithinAt)
    ⟨switch_low,switch_high⟩

def crossing := Classical.choose switch_root

theorem switch_at : crossing ∈ Ioo lo hi ∧ switch crossing = 0 :=
  Classical.choose_spec switch_root

theorem transition (hh : 0 < h) :
    (net h 1 1 < 0 ↔ h < crossing) ∧ (net h 1 1 = 0 ↔ h = crossing) ∧
      (0 < net h 1 1 ↔ crossing < h) := by
  have hx : 1/4 ≤ crossing :=
    le_trans (by norm_num [lo] : (1:ℝ)/4 ≤ lo) switch_at.1.1.le
  have he := switch_identity hh
  have hp : 0 < Real.exp (2*h)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  rcases lt_trichotomy h crossing with ht|ht|ht
  · have hl : switch h < 0 := by
      rcases le_total h (1/4) with h₁|h₁
      · exact switch_early hh h₁
      exact (switch_up h₁ hx ht).trans_eq switch_at.2
    have hn : net h 1 1 < 0 := by
      apply (mul_lt_mul_iff_of_pos_right hp).mp
      rw [he,zero_mul]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hh hl) (by positivity)
    simp [ht,ht.ne,ht.asymm,hn,hn.ne,hn.asymm]
  · have hz : net h 1 1 = 0 := by
      apply mul_right_cancel₀ hp.ne'
      rw [he,show switch h = 0 from ht.symm ▸ switch_at.2,mul_zero,zero_div,zero_mul]
    rw [hz,ht]
    simp
  have hl := switch_at.2.symm.trans_lt (switch_up hx (hx.trans ht.le) ht)
  have hn : 0 < net h 1 1 := by
    apply (mul_pos_iff_of_pos_right hp).mp
    rw [he]
    positivity
  simp [ht,ht.ne',ht.asymm,hn,hn.ne',hn.asymm]

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.switch_low
#print axioms Kasumi.Impact.Port.switch_high
#print axioms Kasumi.Impact.Port.switch_root
#print axioms Kasumi.Impact.Port.switch_at
#print axioms Kasumi.Impact.Port.transition
