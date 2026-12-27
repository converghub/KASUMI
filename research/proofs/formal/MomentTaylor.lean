import MomentPrimitive

noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

open intervalIntegral
def term (D : Jet) (k : ℕ) (p s : ℝ) := D (k+1) s*hinge s k p

variable (h : Smooth a (k+2) D) (hx : Admits a x)
include h

theorem term_cont (p : ℝ) :
    ContinuousOn (term D k p) (Icc a.lo a.hi) :=
  (h.cont _ (by omega)).mul
    (((continuous_id.sub continuous_const).max continuous_const).pow k).continuousOn

include hx

theorem remainder :
    taylor D x k a.hi-D 0 x= -((k:ℝ)+1)*(∫ s in x..a.hi, term D k x s) := by
  rw [←integral_const_mul,integral_eq_sub_of_hasDerivAt_of_le (f:=taylor D x k) hx.2,self]
  · exact (taylor_cont h (by omega : k+1<k+2) x).mono (Icc_subset_Icc_left hx.1)
  · intro s hs
    rw [term,hinge_left hs.1.le]
    exact taylor_der h (by omega) x ⟨hx.1.trans_lt hs.1,hs.2⟩
  · exact ((term_cont h x).mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2
      |>.const_mul _

theorem tail (hk : 0<k) :
    (∫ s in a.lo..a.hi, term D k x s)=(∫ s in x..a.hi, term D k x s) := by
  have h₀ : (∫ s in a.lo..x, term D k x s) = (∫ _ in a.lo..x, (0:ℝ)) := by
    apply integral_congr
    rw [uIcc_of_le hx.1]
    intro s hs
    rw [term,hinge_right hs.2 hk,mul_zero]
  rw [←integral_add_adjacent_intervals (b:=x),h₀,integral_const,smul_zero,zero_add]
  · exact ((term_cont h x).mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
  · exact ((term_cont h x).mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2

theorem formula (hk : 0<k) :
    D 0 x=taylor D x k a.hi+((k:ℝ)+1)*(∫ s in a.lo..a.hi, term D k x s) := by
  rw [tail h hx hk]
  linarith only [remainder h hx]

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.term_cont
#print axioms Kasumi.Buried.Moment.remainder
#print axioms Kasumi.Buried.Moment.tail
#print axioms Kasumi.Buried.Moment.formula
