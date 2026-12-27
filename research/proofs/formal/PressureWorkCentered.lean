import PressureWorkCircle
import PressureWorkErrors

noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable {u f h : Vec E} {p q t : Vec V}
  (cert : Valid g p f h t) (hq : Solves g u q)

def faceCenter (u : Vec E) (p : Vec V) (f h : Vec E) (v : Vec V) :=
  (1/2:ℝ) • (defect g u p f+h+J g v)
def faceRadius (u : Vec E) (p : Vec V) (f h : Vec E) (t v : Vec V) :=
  Real.sqrt (mismatch g (correction g u p f h t) v)/2

omit [Fintype V] [Fintype E] in
theorem center_error (v : Vec V) :
    f-corrected g u q-faceCenter g u p f h v =
      (lift g (q-p)-target g (correction g u p f h t) v).1 := by
  rw [faceCenter,target,lift_apply,lift_apply,correction,Prod.fst_sub,
    Prod.smul_fst,Prod.fst_add,←face_error g u f]
  module

include cert hq
theorem face_ball (v : Vec V) :
    len (R g) (f-corrected g u q-faceCenter g u p f h v) ≤ faceRadius g u p f h t v := by
  have h₁ := face_part g (lift g (q-p)-target g (correction g u p f h t) v)
  rw [circle g ((valid_iff g u p f h t).mp cert) hq] at h₁
  rw [←center_error] at h₁
  rw [faceRadius]
  exact (Real.sqrt_le_sqrt h₁).trans_eq (by
    rw [Real.sqrt_div' _ (show (0:ℝ) ≤ 4 by norm_num),show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]])

theorem face_range (v : Vec V) :
    |len (R g) (f-corrected g u q)-len (R g) (faceCenter g u p f h v)| ≤
      faceRadius g u p f h t v := by
  let a := f-corrected g u q
  let b := faceCenter g u p f h v
  have hs : len (R g) (a-b) ≤ faceRadius g u p f h t v := face_ball g cert hq v
  have hf : len (R g) (b-a)=len (R g) (a-b) := congrArg Real.sqrt (sq_flip _ _ _)
  change |len _ a-len _ b| ≤ _
  exact abs_le.mpr ⟨by linarith only [hs,hf,error_triangle b a (R_nn g)],
    by linarith only [hs,error_triangle a b (R_nn g)]⟩

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.center_error
#print axioms Kasumi.PressureWork.face_ball
#print axioms Kasumi.PressureWork.face_range
