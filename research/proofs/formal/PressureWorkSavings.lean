import PressureWorkCentered

/-! A shifted center and half the mixed radius always improve or match the uncentered triangle bound when exact input norms are used. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable {u f h : Vec E} {p q t : Vec V}
  (cert : Valid g p f h t) (hq : Solves g u q)

theorem radius_origin :
    faceRadius g u p f h t 0 = Real.sqrt (cost g u p f h t)/2 := by
  rw [faceRadius,mismatch,map_zero,sub_zero,cost_eq]

omit [Fintype V] in
theorem center_origin :
    len (R g) (faceCenter g u p f h 0) = len (R g) (defect g u p f+h)/2 := by
  rw [faceCenter,map_zero,add_zero,norm_scale,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

omit [Fintype V] in
theorem center_bound (d h : Vec E) :
    len (R g) (d+h)/2 ≤ len (R g) (d-h)/2 + min (len (R g) h) (len (R g) d) := by
  rw [←min_add_add_left]
  apply le_min
  · have hb := triangle (d-h) ((2:ℝ) • h) (R_nn g)
    rw [norm_scale,abs_of_pos two_pos,show d-h+(2:ℝ) • h=d+h by module] at hb
    linarith only [hb]
  have hb := triangle (h-d) ((2:ℝ) • d) (R_nn g)
  have hf : len (R g) (h-d)=len (R g) (d-h) := congrArg Real.sqrt (sq_flip _ _ _)
  rw [norm_scale,abs_of_pos two_pos,show h-d+(2:ℝ) • d=d+h by module,hf] at hb
  linarith only [hb]

theorem width_saving :
    len (R g) (faceCenter g u p f h 0)+faceRadius g u p f h t 0+
      (Real.sqrt (cost g u p f h t)-len (R g) (defect g u p f-h))/2 ≤
      Real.sqrt (cost g u p f h t)+min (len (R g) h) (len (R g) (defect g u p f)) := by
  rw [radius_origin,center_origin]
  linarith only [center_bound g (defect g u p f) h]

theorem never_worse :
    len (R g) (faceCenter g u p f h 0)+faceRadius g u p f h t 0 ≤
      Real.sqrt (cost g u p f h t)+min (len (R g) h) (len (R g) (defect g u p f)) := by
  have hp : len (R g) (defect g u p f-h) ≤ Real.sqrt (cost g u p f h t) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonnegative t g.nn))
  linarith only [hp,width_saving (u:=u) (f:=f) (h:=h) (p:=p) (t:=t) g]

theorem strictly_better (ht : S g t ≠ 0) :
    len (R g) (faceCenter g u p f h 0)+faceRadius g u p f h t 0 <
      Real.sqrt (cost g u p f h t)+min (len (R g) h) (len (R g) (defect g u p f)) := by
  have hs : 0 < sqN g.s t := (sq_nonnegative t g.nn).lt_of_ne fun hz =>
    ht (funext ((null_iff t g.nn).mp hz.symm))
  have hp : len (R g) (defect g u p f-h) < Real.sqrt (cost g u p f h t) :=
    Real.sqrt_lt_sqrt (sq_nonnegative _ (R_nn g)) (lt_add_of_pos_right _ hs)
  linarith only [hp,width_saving (u:=u) (f:=f) (h:=h) (p:=p) (t:=t) g]

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.radius_origin
#print axioms Kasumi.PressureWork.center_origin
#print axioms Kasumi.PressureWork.center_bound
#print axioms Kasumi.PressureWork.width_saving
#print axioms Kasumi.PressureWork.never_worse
#print axioms Kasumi.PressureWork.strictly_better
