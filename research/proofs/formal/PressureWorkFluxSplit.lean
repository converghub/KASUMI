import PressureWorkBracket

/-! A second exact error partition keeps the face error itself as a separate square. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable {u f h : Vec E} {p q t : Vec V}
  (cert : Valid g p f h t) (hq : Solves g u q)

include cert hq

theorem face_circle :
    sqN (R g) (f-corrected g u q-faceCenter g u p f h 0) +
      sqN g.s (q-p-(1/2:ℝ) • t) = cost g u p f h t/4 := by
  have he := circle g ((valid_iff g u p f h t).mp cert) hq 0
  rw [squares,←center_error,mismatch,map_zero,sub_zero,←cost_eq] at he
  rw [Prod.snd_sub,target,map_zero,add_zero,Prod.smul_snd,lift_apply,correction] at he
  exact he

theorem face_split :
    sqN (R g) (f-corrected g u q)+
      sqN (R g) (f-corrected g u q-(defect g u p f+h))+
      2*sqN g.s (q-p-(1/2:ℝ) • t) =
      sqN (R g) (defect g u p f)+sqN (R g) h + sqN g.s t/2 := by
  have he := face_circle g cert hq
  rw [faceCenter,map_zero,add_zero,sq_sub,sq_scale,map_smul,smul_eq_mul,cost,
    sq_sub _ (defect g u p f) h,sq_add] at he
  rw [sq_sub _ (f-corrected g u q),sq_add]
  linarith only [he]

theorem face_squared :
    sqN (R g) (f-corrected g u q) ≤
      sqN (R g) (defect g u p f)+sqN (R g) h + sqN g.s t/2 := by
  rw [←face_split g cert hq]
  exact (le_add_of_nonneg_right (sq_nonnegative _ (R_nn g))).trans
    (le_add_of_nonneg_right (mul_nonneg zero_le_two (sq_nonnegative _ g.nn)))

theorem mixed_square {D H T : ℝ}
    (hd : sqN (R g) (defect g u p f) ≤ D) (hh : sqN (R g) h ≤ H)
    (ht : sqN g.s t ≤ T) :
    sqN (R g) (f-corrected g u q) ≤ D+H+T/2 :=
  (face_squared g cert hq).trans (add_le_add (add_le_add hd hh) (by linarith))

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.face_circle
#print axioms Kasumi.PressureWork.face_split
#print axioms Kasumi.PressureWork.face_squared
#print axioms Kasumi.PressureWork.mixed_square
