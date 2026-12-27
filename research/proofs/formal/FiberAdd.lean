import FiberPoly

namespace Kasumi.Fiber
open Cut Finset

theorem plus_length (p q : Pol) :
    (plus p q).length=max p.length q.length := by
  induction p,q using plus.induct with
  | case1 q => simp [plus]
  | case2 a p => simp [plus]
  | case3 a p b q h ih =>
    rw [plus,if_pos h,List.length_cons,ih]
    simp only [List.length_cons]
    omega
  | case4 a p b q h e ih =>
    rw [plus,if_neg h,if_pos e,List.length_cons,ih]
    simp only [List.length_cons]
    omega
  | case5 a p b q h e ih =>
    rw [plus,if_neg h,if_neg e,List.length_cons,ih]
    simp only [List.length_cons]
    omega

theorem added (p q : Pol) (x : ℝ) : E (plus p q) x=E p x+E q x := by
  induction p,q using plus.induct with
  | case1 q => simp [plus,E]
  | case2 a p => simp [plus,E]
  | case3 a p b q h ih =>
    rw [plus,if_pos h,E,ih,plus_length,List.length_cons,max_eq_left (by omega)]
    simp only [E,add_assoc]
  | case4 a p b q h e ih =>
    rw [plus,if_neg h,if_pos e,E,ih,plus_length,List.length_cons,max_eq_right (by omega)]
    simp only [E]
    ring
  | case5 a p b q h e ih =>
    rw [plus,if_neg h,if_neg e,E,ih,plus_length,E,E,show p.length=q.length by omega,max_self]
    push_cast
    ring

theorem product (p q : Pol) (x : ℝ) : E (times p q) x=E p x*E q x := by
  induction p with
  | nil => simp [times,E]
  | cons a p ih => rw [times,added,scaled,shifted,ih,E]; ring

theorem slope_length (p : Pol) : (slope p).length=p.length-1 := by
  induction p using slope.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 a b p ih => simp [slope,ih]

theorem differentiates (p : Pol) (x : ℝ) : HasDerivAt (E p) (E (slope p) x) x := by
  induction p using slope.induct with
  | case1 => exact hasDerivAt_const _ _
  | case2 a => simpa [show E [a]=fun _ => (a:ℝ) by ext; simp [E],slope,E] using
      hasDerivAt_const x (a:ℝ)
  | case3 a b p ih =>
    have d := ((hasDerivAt_pow (p.length+1) x).const_mul (a:ℝ)).add ih
    rw [slope,E,slope_length]
    convert d using 1
    simp [mul_assoc]

theorem continuous_E (p : Pol) : Continuous (E p) :=
  continuous_iff_continuousAt.mpr fun x => (differentiates p x).continuousAt

end Kasumi.Fiber
#print axioms Kasumi.Fiber.plus_length
#print axioms Kasumi.Fiber.added
#print axioms Kasumi.Fiber.product
#print axioms Kasumi.Fiber.slope_length
#print axioms Kasumi.Fiber.differentiates
#print axioms Kasumi.Fiber.continuous_E
