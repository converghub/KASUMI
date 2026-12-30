import ImpactConePriceBounds

/-! Free coordinates over an ordered field can be represented by opposite rays. Dual domination on each pair forces exact reconstruction. -/
noncomputable section
namespace Kasumi.Impact.Port.Adaptive
open Cone Finset

variable {K I J : Type} [Field K] [Fintype I] [Fintype J]


def atom (L : (J → K) →ₗ[K] K) (j : J) := L (Pi.basisFun K J j)

theorem expansion (L : (J → K) →ₗ[K] K) (x : J → K) :
    L x = ∑ j, x j * atom L j := by
  have h := congrArg L ((Pi.basisFun K J).sum_repr x)
  simpa only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul,atom] using h.symm

def directions (L : (J → K) →ₗ[K] K) : J ⊕ J → K :=
  Sum.elim (atom L) (-atom L)

def free (z : J ⊕ J → K) : J → K := fun j => z (.inl j)-z (.inr j)

def columns (A : I → (J → K) →ₗ[K] K) (j : J ⊕ J) (i : I) :=
  directions (A i) j

theorem signed_apply (L : (J → K) →ₗ[K] K) (z : J ⊕ J → K) :
    pair (directions L) z = L (free z) := by
  rw [pair,Fintype.sum_sum_type,expansion L]
  simp only [directions,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,free,sub_mul,neg_mul,
    mul_neg,sum_neg_distrib,sum_sub_distrib,mul_comm]
  rw [sub_eq_add_neg]

omit [Fintype I] in
theorem free_apply (A : I → (J → K) →ₗ[K] K) (z : J ⊕ J → K) (i : I) :
    act univ (columns A) z i = A i (free z) := by
  rw [←signed_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem represented {A : I → (J → K) →ₗ[K] K} {L : (J → K) →ₗ[K] K} {w : I → K}
    (h : ∀ j, directions L j ≤ cost (columns A) (columns A) w j) (x : J → K) :
    L x = ∑ i, w i * A i x := by
  have hw (j : J) : atom L j = ∑ i, w i * atom (A i) j := by
    have hp := h (.inl j)
    have hm := h (.inr j)
    simp only [cost,columns,directions,Sum.elim_inl,Sum.elim_inr,min_self,Pi.neg_apply,
      mul_neg,sum_neg_distrib,neg_le_neg_iff] at hp hm
    exact le_antisymm hp hm
  simp only [expansion L x,hw,show ∀ i, A i x = ∑ j, x j * atom (A i) j from
    fun i => expansion (A i) x,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

end Kasumi.Impact.Port.Adaptive
#print axioms Kasumi.Impact.Port.Adaptive.expansion
#print axioms Kasumi.Impact.Port.Adaptive.signed_apply
#print axioms Kasumi.Impact.Port.Adaptive.free_apply
#print axioms Kasumi.Impact.Port.Adaptive.represented
