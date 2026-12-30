import ImpactConePriceJoin

/-! Strong duality from the finite alternative over the original field. A positive last multiplier invokes scaled weak duality. A zero last multiplier would give an improving direction or contradict feasibility. -/
noncomputable section
namespace Kasumi.Impact.Cone.Price
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J : Type} [Fintype I] [Fintype J]
variable {A : J → I → K} {b v : I → K} {u d x z : J → K} {t B : K}


variable (w : Option (I ⊕ J) → K)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem joint_left (j : J) :
    pair w (joint A b u (.inl j)) =
      -(w none*u j) + pair (fun i => w (some (.inl i))) (A j) := by
  simp only [pair,Fintype.sum_option,Fintype.sum_sum_type,joint,mul_zero,sum_const_zero,
    mul_neg,add_zero]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem joint_right (i : I) :
    pair w (joint A b u (.inr i)) =
      w none*b i - act univ A (fun j => w (some (.inr j))) i := by
  simp only [pair,Fintype.sum_option,Fintype.sum_sum_type,joint,mul_zero,sum_const_zero,
    zero_add,mul_neg,sum_neg_distrib,sub_eq_add_neg,act]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem joint_rhs :
    pair w (target b u) =
      pair (fun i => w (some (.inl i))) b - pair u (fun j => w (some (.inr j))) := by
  rw [pair_swap u]
  simp only [pair,Fintype.sum_option,Fintype.sum_sum_type,target,mul_zero,zero_add,mul_neg,
    sum_neg_distrib,sub_eq_add_neg]

theorem compare (hf : Primal univ A b) (hn : ¬ ∃ z, Ray A u z)
    (hv : ∀ i, 0 ≤ v i) (hz : ∀ j, 0 ≤ z j) (ht : 0 ≤ t)
    (ha : ∀ j, t*u j ≤ pair v (A j)) (he : ∀ i, act univ A z i ≤ t*b i) :
    pair u z ≤ pair v b := by
  rcases ht.eq_or_lt with h|h
  · subst t
    obtain ⟨x,hx,hh⟩ := hf
    simp only [zero_mul] at ha he
    have hp : pair u z ≤ 0 := le_of_not_gt fun hu => hn ⟨z,hz,he,hu⟩
    exact hp.trans (complement hx hh hv (fun j _ => ha j))
  exact le_of_mul_le_mul_left ((scaled_lower hz ha).trans (scaled_upper hv he)) h

theorem strong (hf : Primal univ A b) (hn : ¬ ∃ z, Ray A u z) :
    ∃ x v, (∀ j, 0 ≤ x j) ∧ Rows A b x ∧ Supports A u v ∧ pair u x = pair v b := by
  apply extract
  rw [weak_iff]
  intro w hw ha
  rw [joint_rhs,sub_nonneg]
  apply compare hf hn (fun i => hw (some (.inl i))) (fun j => hw (some (.inr j))) (hw none)
  · intro j
    have hh := ha (.inl j) (mem_univ _)
    rw [joint_left,neg_add_eq_sub,sub_nonneg] at hh
    exact hh
  intro i
  have hh := ha (.inr i) (mem_univ _)
  rw [joint_right,sub_nonneg] at hh
  exact hh

end Kasumi.Impact.Cone.Price
#print axioms Kasumi.Impact.Cone.Price.joint_left
#print axioms Kasumi.Impact.Cone.Price.joint_right
#print axioms Kasumi.Impact.Cone.Price.joint_rhs
#print axioms Kasumi.Impact.Cone.Price.compare
#print axioms Kasumi.Impact.Cone.Price.strong
