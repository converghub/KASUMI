import ImpactConeDual

/-! Completeness of the compressed infeasibility test over a linearly ordered field. Certificate lengths do not depend on the number of unknown coordinates. -/
noncomputable section
namespace Kasumi.Impact.Cone
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J L : Type} [Fintype I]

variable [Fintype J] {lo hi A : J → I → K} {y r : I → K} {x d : J → K}


def expand (w : I → K) (k : I × Bool) := if k.2 then max (w k.1) 0 else max (-w k.1) 0

variable {w : I → K}

omit [IsStrictOrderedRing K] [Fintype I] in
theorem expand_nonneg (w : I → K) (k : I × Bool) : 0 ≤ expand w k := by
  unfold expand
  split <;> exact le_max_right _ _

theorem split_cost {a l h : K} (hl : l ≤ h) :
    max a 0*l+max (-a) 0*(-h) = min (a*l) (a*h) := by
  rcases le_total 0 a with ha|ha
  · rw [max_eq_left ha,max_eq_right (neg_nonpos.mpr ha),
      min_eq_left (mul_le_mul_of_nonneg_left hl ha),zero_mul,add_zero]
  rw [max_eq_right ha,max_eq_left (neg_nonneg.mpr ha),
    min_eq_right (mul_le_mul_of_nonpos_left hl ha),zero_mul,zero_add,neg_mul_neg]

theorem split_cap (a t s : K) :
    max a 0*(t+s)+max (-a) 0*(s-t) = a*t+|a| * s := by
  rcases le_total 0 a with ha|ha
  · rw [abs_of_nonneg ha,max_eq_left ha,max_eq_right (neg_nonpos.mpr ha)]
    ring
  rw [abs_of_nonpos ha,max_eq_right ha,max_eq_left (neg_nonneg.mpr ha)]
  ring

theorem expand_signed (hle : ∀ j i, lo j i ≤ hi j i)
    (hw : Signed lo hi y r d w) : Separator (stack lo hi) (rhs y r) d (expand w) := by
  have hc (j : J) : pair (expand w) (stack lo hi j) = cost lo hi w j := by
    rw [pair,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    exact split_cost (a:=w i) (hle j i)
  have hb : pair (expand w) (rhs y r) = cap y r w := by
    rw [pair,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    exact split_cap (w i) (y i) (r i)
  simp only [Separator,hc,hb]
  exact ⟨expand_nonneg w,hw⟩

theorem signed_iff (hle : ∀ j i, lo j i ≤ hi j i) (hr : ∀ i, 0 ≤ r i) (hd : ∀ j, 0 ≤ d j) :
    ¬Outer lo hi y r d ↔ ∃ w, Signed lo hi y r d w := by
  rw [Outer,strict_iff hd]
  exact ⟨fun ⟨_,hv⟩ => ⟨_,compress_sep hle hr hd hv⟩,fun ⟨_,hw⟩ => ⟨_,expand_signed hle hw⟩⟩

end Kasumi.Impact.Cone
#print axioms Kasumi.Impact.Cone.expand_nonneg
#print axioms Kasumi.Impact.Cone.split_cost
#print axioms Kasumi.Impact.Cone.split_cap
#print axioms Kasumi.Impact.Cone.expand_signed
#print axioms Kasumi.Impact.Cone.signed_iff
