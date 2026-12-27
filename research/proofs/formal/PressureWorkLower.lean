import PressureWorkRows
import PressureWorkGeometry

/-! A residual test with a computable scale and diagonal majorant. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable (u : Vec E) (p : Vec V)

variable {q : Vec V} (hq : Solves g u q) {L K : ℝ} (hL : 0 < L) (hK : 0 < K)

include hq hL hK
theorem scaled_test (w : Vec V) :
    2*L*dot V w (residual g u p)-energy g w/K ≤ 2*L^2*K*gap g p q := by
  have he := lower_pressure g u p hq ((1/(L*K)) • w)
  rw [variation,map_smul,LinearMap.smul_apply,smul_eq_mul,←projection_sq g (_ • _),
    map_smul,square_scalar,projection_sq] at he
  rw [gap]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he (show 0 ≤ L^2*K by positivity)).trans ?_)
  · exact le_of_eq (by field_simp; ring)
  exact le_of_eq (by ring)

def test (a x : Vec V) : Vec V := fun i => a i*x i

theorem diagonal_test {a x : Vec V} (ha : ∀ i, 0 ≤ a i)
    (hr : ∀ i, row g i*a i ≤ K) (hx : Coherent g x) :
    ∑ i, a i*(2*x i*(L*residual g u p i)-(x i)^2) ≤ 2*L^2*K*gap g p q := by
  have hw : Coherent g (test a x) := by
    intro e
    rw [test,test,mul_mul_mul_comm]
    exact mul_nonneg (mul_nonneg (ha _) (ha _)) (hx e)
  refine le_trans ?_ (scaled_test g u p hq hL hK (test a x))
  have hd : energy g (test a x)/K ≤ ∑ i, a i*(x i)^2 := by
    rw [div_le_iff₀ hK,sum_mul]
    apply (row_bound g hw).trans
    refine sum_le_sum fun i _ => ?_
    rw [test]
    nlinarith only [mul_le_mul_of_nonneg_right (hr i) (mul_nonneg (ha i) (sq_nonneg (x i)))]
  refine le_trans ?_ (sub_le_sub le_rfl hd)
  rw [dot_sum,mul_sum,←sum_sub_distrib]
  exact sum_le_sum fun i _ => by rw [test]; exact le_of_eq (by ring)

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.scaled_test
#print axioms Kasumi.PressureWork.diagonal_test
