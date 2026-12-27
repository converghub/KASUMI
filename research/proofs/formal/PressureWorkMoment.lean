import PressureWorkRigid

/-! The interior search direction is exactly gauge independent. Any initial guess for a converged pressure computation can be used. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g k : Mesh V E) (hs : SameLayout g k) (hw : g.w=k.w)
  {u : Vec E} (p : Vec V) (f : Vec E) {z : Vec V}

theorem store_same {x y : Vec V} (he : energy g (x-y)=0) : sqN g.s x=sqN g.s y := by
  have h := ((kernel ..).mp he).2
  rw [sq_sum,sq_sum]
  refine sum_congr rfl fun i _ => ?_
  have hh : g.s i * (x i-y i) = 0 := congrFun h i
  rcases mul_eq_zero.mp hh with ht|ht
  · rw [ht,zero_mul,zero_mul]
  rw [sub_eq_zero.mp ht]

include hs
theorem interior_unique {b : ℝ} (hb : b ∈ Domain) (hl : 0 < b) (hr : b < 1)
    {y : Vec V} (hy : Solves (interpolate g k hb) u y)
    (hz : Solves (interpolate g k hb) u z) : rate g k p y=rate g k p z := by
  have he := any_gauge _ u hy hz
  rw [path_energy g k hb hs] at he
  have ha := mul_nonneg (sub_nonneg.mpr hr.le) (energy_nn g (y-z))
  have hc := mul_nonneg hl.le (energy_nn k (y-z))
  have h₀ : energy g (y-z)=0 := (mul_eq_zero.mp
    (show (1-b)*energy g (y-z)=0 by linarith only [he,ha,hc])).resolve_left
      (sub_pos.mpr hr).ne'
  have h₁ : energy k (y-z)=0 := (mul_eq_zero.mp
    (show b*energy k (y-z)=0 by linarith only [he,ha,hc])).resolve_left hl.ne'
  have diff (x : Vec V) : sqN (k.s-g.s) x=sqN k.s x-sqN g.s x := by
    rw [sq_sum,sq_sum,sq_sum,←sum_sub_distrib]
    exact sum_congr rfl fun i _ => sub_mul _ _ _
  rw [rate,rate,diff y,diff z,store_same g h₀,store_same k h₁]

theorem measured_direction {b : ℝ} (hb : b ∈ Domain) (hl : 0 < b) (hr : b < 1)
    (hz : Solves (interpolate g k hb) u z) :
    directionAt g k u p b=rate g k p z :=
  interior_unique g k hs p hb hl hr (trial_solves g k hb) hz

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.store_same
#print axioms Kasumi.PressureWork.interior_unique
#print axioms Kasumi.PressureWork.measured_direction
