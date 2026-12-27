import RayGenerator
import TransferSensors

/-! The unknown pressure depth is recovered as the unique positive companion root. Its coefficients use only the proposed heat limit. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

variable {B C d r t : ℝ}

variable {o e : ℝ}
variable {F : Subfield ℝ}
variable {q : ι → Channel ℝ}
variable {B₀ r₀ d₀ e₀ : ℚ}

def normGap {R : Type} [_root_.Field R] (N : ℕ) (B r : R) :=
  4*(N:R)/(B*r)-4*N
def value {R : Type} [_root_.Field R] (N : ℕ) (B r : R) (j : ℕ) :=
  (term N j:R)*B^(j+1)/normGap N B r

theorem recover_den (hn : 0<N) (hB : 0<B) (hd : 0<d) :
    4*(N:ℝ)/(B*heatGap N B d)=result (B/d) N := by
  rw [homogeneous hd.ne',←div_div_eq_mul_div]
  field_simp;ring

theorem balance (hn : 0<N) (hB : 0<B) (hd : 0<d) :
    normGap N B (heatGap N B d) =
      ∑ j∈Finset.range N,(term N j:ℝ)*(B/d)^(j+1) := by
  rw [normGap,recover_den hn hB hd,result_sum,add_sub_cancel_left]

theorem norm_pos (hn : 0<N) (hB : 0<B) (hd : 0<d) :
    0<normGap N B (heatGap N B d) := by
  rw [balance hn hB hd]
  exact Finset.sum_pos (fun j hj => mul_pos (Nat.cast_pos.mpr
    (positive (Finset.mem_range.mp hj))) (by positivity)) (Finset.nonempty_range_iff.mpr hn.ne')

theorem score_eq (hn : 0<N) (hB : 0<B) (hd : 0<d) :
    ∑ j∈Finset.range N,value N B (heatGap N B d) j*d⁻¹^j=d := by
  have hp := norm_pos hn hB hd
  have he : ∀ j, value N B (heatGap N B d) j*d⁻¹^j=
      (term N j:ℝ)*(B/d)^(j+1)*d/normGap N B (heatGap N B d) := by
    intro j
    rw [value,div_pow,pow_succ d]
    field_simp;ring
  simp_rw [he]
  rw [←Finset.sum_div,←Finset.sum_mul,←balance hn hB hd,mul_div_cancel_left₀ _ hp.ne']

end Kasumi.Buried.Moment.Higher.Transfer
#print axioms Kasumi.Buried.Moment.Higher.Transfer.recover_den
#print axioms Kasumi.Buried.Moment.Higher.Transfer.balance
#print axioms Kasumi.Buried.Moment.Higher.Transfer.norm_pos
#print axioms Kasumi.Buried.Moment.Higher.Transfer.score_eq
