import PressureWorkGeometry
import PressureWorkPotential

noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable (u : Vec E) (p : Vec V)

def Valid (f h : Vec E) (t : Vec V) := balance g p f = B g h + S g t
def correction (f h : Vec E) (t : Vec V) : Joint V E := (h-defect g u p f,t)
def Carries (x : Joint V E) := load g x = residual g u p
def cost (f h : Vec E) (t : Vec V) :=
  sqN (R g) (defect g u p f-h)+sqN g.s t

variable (f h : Vec E) (t : Vec V)

omit [Fintype V] in
theorem valid_iff : Valid g p f h t ↔ Carries g u p (correction g u p f h t) := by
  rw [Valid,Carries,load_apply,correction,pressure_residual g u p f]
  simp only [map_sub]
  constructor
  · intro he
    rw [he]; abel
  intro he
  apply sub_eq_zero.mp
  refine Eq.trans ?_ (sub_eq_zero.mpr he.symm)
  abel

omit [Fintype V] in
theorem rebuild : Valid g p f h t ↔ B g (f-h) = S g (p+t) := by
  rw [Valid,balance,map_sub,map_add]
  constructor <;> intro he <;> apply sub_eq_zero.mp <;>
    refine Eq.trans ?_ (sub_eq_zero.mpr he) <;> abel

theorem cost_eq : cost g u p f h t = square g (correction g u p f h t) := by
  rw [cost,squares,correction,sq_flip]

omit [Fintype V] [Fintype E] in
theorem zero_defect : defect g u p f=0 ↔ f=corrected g u p := by
  rw [defect,corrected,←eq_sub_iff_add_eq]
  constructor <;> intro he <;> apply sub_eq_zero.mp <;>
    refine Eq.trans ?_ (sub_eq_zero.mpr he) <;> abel

omit [Fintype V] in
theorem solve_change {q : Vec V} (hq : Solves g u q) :
    A g (q-p)=residual g u p := by rw [map_sub,show A g q=B g u from hq,residual]

variable {u p} {x : Joint V E} (hx : Carries g u p x) {q : Vec V} (hq : Solves g u q)
include hx

theorem dual_gap (v : Vec V) :
    square g (x-lift g v) = square g x-variation g u p v := by
  rw [square_sub,pair_comm,dual,show load g x=residual g u p from hx,
    variation,projection_sq]
  ring

include hq

theorem orthogonal (v : Vec V) :
    pair g (lift g v) (x-lift g (q-p))=0 := by
  rw [dual,map_sub,compose,solve_change g u p hq,
    show load g x=residual g u p from hx,sub_self,map_zero]

theorem error_exact :
    energy g (q-p) + square g (x-lift g (q-p)) = square g x := by
  rw [dual_gap g hx,variation,←solve_change g u p hq,energy]
  ring

theorem error_upper : energy g (q-p) ≤ square g x := by
  linarith only [error_exact g hx hq,positive g (x-lift g (q-p))]

theorem sharp_iff :
    energy g (q-p)=square g x ↔
      x.1 = J g (q-p) ∧ S g x.2 = S g (q-p) := by
  rw [←show square g (x-lift g (q-p))=0 ↔ energy g (q-p)=square g x by
    rw [←error_exact g hx hq]; constructor <;> intro <;> linarith]
  rw [square_null,Prod.fst_sub,Prod.snd_sub,lift_apply,map_sub (S g),sub_eq_zero,sub_eq_zero]

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.valid_iff
#print axioms Kasumi.PressureWork.rebuild
#print axioms Kasumi.PressureWork.cost_eq
#print axioms Kasumi.PressureWork.zero_defect
#print axioms Kasumi.PressureWork.solve_change
#print axioms Kasumi.PressureWork.dual_gap
#print axioms Kasumi.PressureWork.orthogonal
#print axioms Kasumi.PressureWork.error_exact
#print axioms Kasumi.PressureWork.error_upper
#print axioms Kasumi.PressureWork.sharp_iff
