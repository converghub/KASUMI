import FiberAccept

/-! An affine pencil on a rational interval is dominated by one rational matrix. Failure of its positivity excludes the entire interval. -/
namespace Kasumi.Fiber
open Cut Finset

variable {n : ℕ} (A : Line ℚ n) (I : Box ℚ) (v : Vec ℝ n)

def gap (i j : Fin n) : ℚ := |A.2 i j-A.1 i j|
def rowBound (i : Fin n) : ℚ := ∑ j, (gap A i j+gap A j i)
def pad : Mat ℚ n := fun i j => atValue A I.1 i j+
  if i=j then width I*rowBound A i else 0

noncomputable def margin := ∑ i, v i*v i*(rowBound A i : ℝ)

theorem pad_q :
    q (mr (pad A I)) v = q (atValue (lr A) (I.1:ℝ)) v+(width I:ℝ)*margin A v := by
  rw [at_real]
  simp only [q,mr,pad,Rat.cast_add,apply_ite Rat.cast,Rat.cast_mul,Rat.cast_zero,
    mul_add,mul_ite,mul_zero,sum_add_distrib,margin,mul_sum,Finset.sum_ite_eq]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp
  ring

theorem margin_q :
    margin A v = ∑ i, ∑ j, (v i*v i+v j*v j)*(gap A i j:ℝ) := by
  simp only [margin,rowBound,Rat.cast_sum,Rat.cast_add,add_mul,mul_sum,mul_add,sum_add_distrib]
  congr 1
  exact sum_comm

theorem unit_gap (x y c : ℝ) : x*y*c ≤ (x*x+y*y)*|c| := by
  have h : |x*y| ≤ x*x+y*y := by
    rw [abs_le]
    constructor <;> nlinarith only [sq_nonneg x,sq_nonneg y,sq_nonneg (x-y),sq_nonneg (x+y)]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _))

theorem margin_slope : q (lr A).2 v-q (lr A).1 v ≤ margin A v := by
  rw [margin_q,q,q,←sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [←sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [←mul_sub,gap,Rat.cast_abs,Rat.cast_sub]
  exact unit_gap ..

end Kasumi.Fiber
#print axioms Kasumi.Fiber.pad_q
#print axioms Kasumi.Fiber.margin_q
#print axioms Kasumi.Fiber.unit_gap
#print axioms Kasumi.Fiber.margin_slope
