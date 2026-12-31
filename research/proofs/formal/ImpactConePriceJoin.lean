import ImpactConePriceWeak

/-! One matrix encodes the primal inequalities, the dual inequalities and the reverse weak bound. Its last right hand side is zero. -/
noncomputable section
namespace Kasumi.Impact.Cone.Price
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J : Type} [Fintype I] [Fintype J]
variable {A : J → I → K} {b v : I → K} {u d x z : J → K} {t B : K}


def joint (A : J → I → K) (b : I → K) (u : J → K) :
    J ⊕ I → Option (I ⊕ J) → K
  | .inl j, none => -u j
  | .inr i, none => b i
  | .inl j, some (.inl i) => A j i
  | .inr _, some (.inl _) => 0
  | .inl _, some (.inr _) => 0
  | .inr i, some (.inr j) => -A j i

def target (b : I → K) (u : J → K) : Option (I ⊕ J) → K
  | none => 0
  | some (.inl i) => b i
  | some (.inr j) => -u j

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem joint_primal (w : J ⊕ I → K) (i : I) :
    act univ (joint A b u) w (some (.inl i)) = act univ A (fun j => w (.inl j)) i := by
  simp only [act,Fintype.sum_sum_type,joint,mul_zero,sum_const_zero,add_zero]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem joint_dual (w : J ⊕ I → K) (j : J) :
    act univ (joint A b u) w (some (.inr j)) = -pair (fun i => w (.inr i)) (A j) := by
  simp only [act,Fintype.sum_sum_type,joint,mul_zero,sum_const_zero,zero_add,pair,mul_neg,
    sum_neg_distrib]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem joint_cost (w : J ⊕ I → K) :
    act univ (joint A b u) w none =
      -pair u (fun j => w (.inl j))+pair (fun i => w (.inr i)) b := by
  rw [pair_swap u]
  simp only [act,Fintype.sum_sum_type,joint,pair,mul_neg,sum_neg_distrib]

theorem extract (h : Primal univ (joint A b u) (target b u)) :
    ∃ x v, (∀ j, 0 ≤ x j) ∧ Rows A b x ∧ Supports A u v ∧ pair u x = pair v b := by
  obtain ⟨w,hw,he⟩ := h
  let x : J → K := fun j => w (.inl j)
  let v : I → K := fun i => w (.inr i)
  have hx : ∀ j, 0 ≤ x j := fun j => hw (.inl j)
  have ha : Rows A b x := by
    intro i
    have hh := he (some (.inl i))
    rw [joint_primal,target] at hh
    exact hh
  have hv : Supports A u v := by
    refine ⟨fun i => hw (.inr i),fun j => ?_⟩
    have hh := he (some (.inr j))
    rw [joint_dual,target,neg_le_neg_iff] at hh
    exact hh
  refine ⟨x,v,hx,ha,hv,le_antisymm (weak hx ha hv) ?_⟩
  have hh := he none
  rw [joint_cost,target] at hh
  change -pair u x+pair v b ≤ 0 at hh
  linarith only [hh]

end Kasumi.Impact.Cone.Price
#print axioms Kasumi.Impact.Cone.Price.joint_primal
#print axioms Kasumi.Impact.Cone.Price.joint_dual
#print axioms Kasumi.Impact.Cone.Price.joint_cost
#print axioms Kasumi.Impact.Cone.Price.extract
