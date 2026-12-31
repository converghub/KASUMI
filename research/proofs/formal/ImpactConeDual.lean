import ImpactConeInterpolation

/-! One signed multiplier per instrument, including at a face where the cost upper bound is zero. Opposing weights on a single interval can always be compressed. -/
noncomputable section
namespace Kasumi.Impact.Cone
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J L : Type} [Fintype I]

variable [Fintype J] {lo hi A : J → I → K} {y r : I → K} {x d : J → K}


def cost (lo hi : J → I → K) (w : I → K) (j : J) :=
  ∑ i, min (w i*lo j i) (w i*hi j i)

def cap (y r w : I → K) := ∑ i, (w i*y i + |w i| * r i)

def Signed (lo hi : J → I → K) (y r : I → K) (d : J → K) (w : I → K) :=
  (∀ j, 0 ≤ cost lo hi w j) ∧ cap y r w ≤ 0 ∧
  cap y r w < ∑ j, d j*cost lo hi w j

def compress (v : I × Bool → K) (i : I) := v (i,true)-v (i,false)

theorem two_cost {a b l h : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : l ≤ h) :
    a*l+b*(-h) ≤ min ((a-b)*l) ((a-b)*h) := by
  apply le_min
  · linarith only [mul_le_mul_of_nonneg_left hl hb]
  linarith only [mul_le_mul_of_nonneg_left hl ha]

theorem two_cap {a b t s : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    (a-b)*t+|a-b| * s ≤ a*(t+s)+b*(s-t) := by
  have hh : |a-b| ≤ a+b := abs_le.mpr ⟨by linarith only [ha],by linarith only [hb]⟩
  linarith only [mul_le_mul_of_nonneg_right hh hs]

theorem compress_sep {v : I × Bool → K} (hle : ∀ j i, lo j i ≤ hi j i) (hr : ∀ i, 0 ≤ r i)
    (hd : ∀ j, 0 ≤ d j) (hv : Separator (stack lo hi) (rhs y r) d v) :
    Signed lo hi y r d (compress v) := by
  obtain ⟨hv,hc,hb,h⟩ := hv
  have hc' : ∀ j, pair v (stack lo hi j) ≤ cost lo hi (compress v) j := by
    intro j
    rw [pair,Fintype.sum_prod_type]
    refine sum_le_sum fun i _ => ?_
    rw [Fintype.sum_bool]
    exact two_cost (hv (i,true)) (hv (i,false)) (hle j i)
  have hb' : cap y r (compress v) ≤ pair v (rhs y r) := by
    rw [pair,Fintype.sum_prod_type]
    refine sum_le_sum fun i _ => ?_
    rw [Fintype.sum_bool]
    exact two_cap (hv (i,true)) (hv (i,false)) (hr i)
  exact ⟨fun j => (hc j).trans (hc' j),hb'.trans hb,
    (hb'.trans_lt h).trans_le (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc' j) (hd j))⟩

end Kasumi.Impact.Cone
#print axioms Kasumi.Impact.Cone.two_cost
#print axioms Kasumi.Impact.Cone.two_cap
#print axioms Kasumi.Impact.Cone.compress_sep
