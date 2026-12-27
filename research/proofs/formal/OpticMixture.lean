import OpticSelect
import TransferSensors

/-! Every power shifted below the floor is a positive mixture of floor powers after subtracting the minimum and normalizing by dynamic range. Its contrast is strictly suboptimal. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}
open Transfer
variable {s w r₀ : ℝ}

def spanPow {R : Type} [Ring R] (k : ℕ) (s w : R) := (s+w)^k-s^k
def blend (k : ℕ) (s w : ℝ) (j : ℕ) :=
  (k.choose j:ℝ)*s^(k-j)*w^j

theorem span_pos (hk : 0<k) (hs : 0≤s) (hw : 0<w) : 0<spanPow k s w :=
  sub_pos.mpr (pow_lt_pow_left₀ (lt_add_of_pos_right _ hw) hs hk.ne')

theorem total (k : ℕ) (s w : ℝ) :
    spanPow k s w=∑ j∈Finset.range k, blend k s w (j+1) := by
  have ht : (s+w)^k=∑ j∈Finset.range (k+1), blend k s w j := by
    rw [add_comm,add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [blend];ring
  rw [spanPow,ht,Finset.sum_range_succ']
  simp [blend]

theorem centered_mix (hn : 0<N) (k : ℕ) (s w x : ℝ) :
    sense N k s (x*w/4)=
      ∑ j∈Finset.range k, blend k s w (j+1)*visibility N (j+1) x := by
  rw [sense,Finset.sum_range_succ']
  have hz : gain N k s 0=0 := by rw [gain,vanishes hn,Nat.cast_zero,mul_zero]
  rw [hz,zero_mul,add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gain,blend,visibility,show x*w/4=w*(x/4) by ring,mul_pow]
  ring

theorem dominated (hn : 2≤N) (hx : 0<x) (h : First N x k)
    (i : ℕ) (hs : 0≤s) (hw : 0<w) :
    sense N i s (x*w/4) ≤ visibility N k x*spanPow i s w := by
  rw [centered_mix (by omega : 0<N),total,mul_comm,Finset.sum_mul]
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
    (strongest hn hx h (j+1)) (by unfold blend;positivity))

theorem loss (hn : 2≤N) (hx : 0<x) (h : First N x k)
    (hi : 0< i) (hs : 0<s) (hw : 0<w) :
    sense N i s (x*w/4) < visibility N k x*spanPow i s w := by
  rw [centered_mix (by omega : 0<N),total,mul_comm,Finset.sum_mul]
  refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left
    (strongest hn hx h (j+1)) (by unfold blend;positivity)) ⟨0,Finset.mem_range.mpr hi,?_⟩
  apply mul_lt_mul_of_pos_left
  · rw [visibility,vanishes (show 0+1<N by omega),Nat.cast_zero,zero_mul]
    exact seen (by omega) h.start hx
  have hc : 0< i.choose (0+1) := Nat.choose_pos (by omega)
  unfold blend;positivity

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.span_pos
#print axioms Kasumi.Buried.Moment.Higher.Optic.total
#print axioms Kasumi.Buried.Moment.Higher.Optic.centered_mix
#print axioms Kasumi.Buried.Moment.Higher.Optic.dominated
#print axioms Kasumi.Buried.Moment.Higher.Optic.loss
