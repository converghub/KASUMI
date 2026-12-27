import FiberMatrix

namespace Kasumi.Fiber
open Cut Finset

variable {n : ℕ}
def Positive (M : Mat ℝ n) := ∀ v, 0 ≤ q M v

theorem positive_zero (M : Mat ℝ 0) : Positive M := by
  intro v
  simp [q]

theorem diagonal {M : Mat ℝ (n+1)} (h : Positive M) : 0 ≤ entry M :=
  le_of_not_gt fun hn => not_le_of_gt (negative_entry M hn) (h _)

theorem first_zero {M : Mat ℝ (n+1)} (h : entry M=0) :
    Positive M ↔ (∀ i, row M i=0) ∧ Positive (tail M) := by
  constructor
  · intro hp
    have hb : pair (row M) (row M)=0 := by
      by_contra hc
      have hh := hp (flare M)
      rw [off_diagonal M h hc] at hh
      norm_num at hh
    refine ⟨pair_self _ hb,fun v => ?_⟩
    rw [←zero_row M 0 v h hb]
    exact hp _
  rintro ⟨h₁,h₂⟩ v
  have hh : pair (row M) (row M)=0 := by simp [pair,h₁]
  rw [←join_all v,zero_row M _ _ h hh]
  exact h₂ _

theorem first_pos {M : Mat ℝ (n+1)} (h : 0 < entry M) :
    Positive M ↔ Positive (schur M) := by
  constructor
  · intro hp v
    have hv := hp (lift M v)
    rw [lift,complete M _ _ h.ne',neg_add_cancel,zero_pow (by decide : 2≠0),mul_zero,zero_add] at hv
    exact hv
  intro hp v
  rw [←join_all v,complete M _ _ h.ne']
  exact add_nonneg (mul_nonneg h.le (sq_nonneg _)) (hp _)

variable {A : PM (n+1)} {x : ℝ}
theorem congruence (h : 0 < entry (value A x)) (v : Vec ℝ n) :
    q (value (reduce A) x) v = entry (value A x)*q (schur (value A x)) v := by
  simp only [q,at_reduce A x h,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem remove_pos (h : 0 < E (first A) x) :
    Positive (value A x) ↔ Positive (value (reduce A) x) := by
  rw [at_first] at h
  rw [first_pos h]
  simp only [Positive,congruence h,mul_nonneg_iff_of_pos_left h]

theorem remove_zero (h : E (first A) x=0) :
    Positive (value A x) ↔ (∀ p ∈ vanish A, E p x=0) ∧ Positive (value (rest A) x) := by
  rw [at_first] at h
  rw [first_zero h,at_vanish,at_rest,and_iff_right h]

end Kasumi.Fiber
#print axioms Kasumi.Fiber.positive_zero
#print axioms Kasumi.Fiber.diagonal
#print axioms Kasumi.Fiber.first_zero
#print axioms Kasumi.Fiber.first_pos
#print axioms Kasumi.Fiber.congruence
#print axioms Kasumi.Fiber.remove_pos
#print axioms Kasumi.Fiber.remove_zero
