import FiberCommon

namespace Kasumi.Fiber
open Cut Finset

def leading : Pol → Prop
  | [] => False
  | a::_ => a≠0

theorem common_length (p q : Pol) :
    (leading p → (common p q).length ≤ p.length) ∧
    (leading q → (common p q).length ≤ q.length) := by
  induction p,q using common.induct with
  | case1 q => exact ⟨False.elim,fun _ => by rw [common]; exact trim_len q⟩
  | case2 a p => exact ⟨fun _ => by rw [common]; exact trim_len _,False.elim⟩
  | case3 p b q ih =>
    rw [common,if_pos rfl]
    exact ⟨fun ha => (ha rfl).elim,ih.2⟩
  | case4 a p q h ih =>
    rw [common,if_neg h,if_pos rfl]
    exact ⟨ih.1,fun hb => (hb rfl).elim⟩
  | case5 a p b q h e g ih =>
    rw [common,if_neg h,if_neg e,if_pos g]
    exact ⟨fun _ => (ih.2 e).trans (by simp [g]),ih.2⟩
  | case6 a p b q h e g ih =>
    rw [common,if_neg h,if_neg e,if_neg g]
    exact ⟨ih.1,fun _ => (ih.1 h).trans (by simp only [List.length_cons]; omega)⟩

theorem common_at (p q : Pol) (x : ℝ) :
    E (common p q) x=0 ↔ E p x=0 ∧ E q x=0 := by
  induction p,q using common.induct with
  | case1 q => simp [common,trimmed,E]
  | case2 a p => simp [common,trimmed,E]
  | case3 p b q ih => rw [common,if_pos rfl,ih]; simp [E]
  | case4 a p q h ih => rw [common,if_neg h,if_pos rfl,ih]; simp [E]
  | case5 a p b q h e g ih =>
    rw [common,if_neg h,if_neg e,if_pos g,ih,cancel_at x e g]
    constructor <;> rintro ⟨ha,hb⟩ <;> simp_all only [zero_mul,sub_zero,true_and,and_self]
  | case6 a p b q h e g ih =>
    rw [common,if_neg h,if_neg e,if_neg g,ih,cancel_at x h (le_of_not_ge g)]
    constructor <;> rintro ⟨ha,hb⟩ <;> simp_all only [zero_mul,sub_zero,true_and,and_self]

def joint : List Pol → Pol
  | [] => []
  | p::ps => common p (joint ps)

theorem joint_at (ps : List Pol) (x : ℝ) :
    E (joint ps) x=0 ↔ ∀ p ∈ ps, E p x=0 := by
  induction ps with
  | nil => simp [joint,E]
  | cons p ps ih => rw [joint,common_at,ih,List.forall_mem_cons]

end Kasumi.Fiber
#print axioms Kasumi.Fiber.common_length
#print axioms Kasumi.Fiber.common_at
#print axioms Kasumi.Fiber.joint_at
