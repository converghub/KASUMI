import TransferTouch
import TransferAxis
import PositiveSum

/-! Two opposite positive polynomial sums force the pressure depth into the coefficient field whenever the reported gap belongs to it. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

variable {B C d r t : ℝ}

variable {o e : ℝ}
variable {F : Subfield ℝ}

theorem state_field (hB : B∈F) (hd : d∈F) (N : ℕ) :
    (state B d N).1∈F ∧ (state B d N).2∈F := by
  induction N with
  | zero => exact ⟨F.zero_mem,F.one_mem⟩
  | succ n ih =>
    rw [state]
    have hu := F.add_mem (F.mul_mem hd ih.1) ih.2
    exact ⟨hu,F.add_mem (F.mul_mem hd ih.2) (F.mul_mem hB hu)⟩

theorem forward (hB : B∈F) (hd : d∈F) (N : ℕ) : heatGap N B d∈F :=
  F.div_mem (F.mul_mem (F.mul_mem (ofNat_mem F 4) (natCast_mem F _)) (F.pow_mem hd N))
    (F.mul_mem (F.mul_mem hB (F.add_mem hB (F.mul_mem (ofNat_mem F 4) hd)))
      (state_field hB hd N).1)

theorem via_gap (hn : 0<N) (hB : B∈F) (hB' : 0<B) (hd : 0<d)
    (hh : heatGap N B d∈F) : result (B/d) N∈F := by
  rw [homogeneous hd.ne'] at hh
  have he := F.div_mem (F.div_mem (F.mul_mem (ofNat_mem F 4) (natCast_mem F N)) hh) hB
  rw [div_div_cancel₀ (by positivity : (4:ℝ)*N≠0),mul_div_cancel_left₀ _ hB'.ne'] at he
  exact he

theorem reverse (hn : 0<N) (hk : N≤k) (hB : B∈F) (hB' : 0<B)
    (hx : x∈F) (hx' : 0≤x) (hd : 0<d)
    (hh : heatGap N B d∈F) (hs : sense N k x d∈F) : d∈F := by
  have hp := via_gap hn hB hB' hd hh
  rw [polynomial,div_eq_mul_inv] at hp
  simp_rw [mul_pow,←mul_assoc] at hp
  have hc : (0:ℝ)<coef N 1 := by exact_mod_cast positive (k:=0) hn
  have hg : (0:ℝ)<coefficient N k := by exact_mod_cast positive_coefficient hn hk
  have he := Kasumi.Positive.mem_of_sum (s:=Finset.range (N+1)) (t:=Finset.range (k+1))
    (A:=fun j => (coef N j:ℝ)*B^j) (B:=gain N k x) F (_root_.inv_pos.mpr hd)
    (fun _ _ => F.mul_mem (natCast_mem F _) (F.pow_mem hB _))
    (fun _ _ => F.mul_mem (F.mul_mem (natCast_mem F _) (F.pow_mem hx _)) (natCast_mem F _))
    (fun _ _ => by positivity) (fun j _ => gain_nonneg _ _ j hx')
    (Finset.mem_range.mpr (by omega)) (by positivity)
    ⟨k,Finset.mem_range.mpr (by omega),by omega,by rw [top];exact hg⟩ hp
    (by rw [inv_inv];exact hs)
  simpa only [inv_inv] using F.inv_mem he

end Kasumi.Buried.Moment.Higher.Transfer
#print axioms Kasumi.Buried.Moment.Higher.Transfer.state_field
#print axioms Kasumi.Buried.Moment.Higher.Transfer.forward
#print axioms Kasumi.Buried.Moment.Higher.Transfer.via_gap
#print axioms Kasumi.Buried.Moment.Higher.Transfer.reverse
