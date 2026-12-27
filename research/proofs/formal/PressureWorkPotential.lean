import PressureWorkEnergy

/-! A pressure optimum and its stored-face counterpart need separate error estimates. The signed term has no reciprocal density sum for harmonic face weights. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

variable (u : Vec E) (p : Vec V) (f : Vec E)

def value := dot E (G g p) u - energy g p/2
def stored := (sqN (R g) u - sqN (R g) f - sqN g.s p)/2
def signed := -bil (R g) f (defect g u p f)
def variation (z : Vec V) := 2*dot V z (residual g u p)-energy g z
def gap (q : Vec V) := energy g (q-p)/2

omit [Fintype V] in
theorem signed_formula :
    signed g u p f = -∑ e, f e*(R g e*(f e-u e)+G g p e) := by
  rw [signed,bil_sum]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  simp only [defect,Pi.add_apply,Pi.sub_apply,mem_J,R]
  have hw := g.pos e
  field_simp
  ring_nf
  simp

theorem perfect : stored g u p (corrected g u p) = value g u p := by
  rw [stored,value,corrected,sq_sub,commute _ u,adjoint,green,expandedJ]
  ring

theorem defect_work :
    stored g u p f = value g u p+signed g u p f+sqN (R g) (defect g u p f)/2 := by
  have ht : corrected g u p=f-defect g u p f := by unfold corrected defect; abel
  rw [←perfect,ht,stored,stored,signed,sq_sub]; ring

theorem primal (v : Vec V) : value g u (p+v)-value g u p = variation g u p v/2 := by
  rw [value,value,variation,←green,←green,map_add (dot V),LinearMap.add_apply,
    energy_add,residual,map_sub,self_adjoint g p v]
  ring

theorem maximizer {q : Vec V} (hq : Solves g u q) :
    value g u q-value g u p=gap g p q := by
  rw [value,value,gap,energy_sub,←green,←green,←show A g q=B g u from hq,
    self_adjoint g q p,←show energy g q=dot V q (A g q) from rfl]
  ring

theorem work_identity {q : Vec V} (hq : Solves g u q) :
    stored g u p f-value g u q =
      signed g u p f+sqN (R g) (defect g u p f)/2-gap g p q := by
  linarith only [defect_work g u p f,maximizer g u p hq]

theorem lower_pressure {q : Vec V} (hq : Solves g u q) (v : Vec V) :
    variation g u p v ≤ energy g (q-p) := by
  have hh := maximizer g u (p+v) hq
  have he := maximizer g u p hq
  unfold gap at hh he
  linarith only [primal g u p v,hh,he,energy_nn g (q-(p+v))]

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.signed_formula
#print axioms Kasumi.PressureWork.perfect
#print axioms Kasumi.PressureWork.defect_work
#print axioms Kasumi.PressureWork.primal
#print axioms Kasumi.PressureWork.maximizer
#print axioms Kasumi.PressureWork.work_identity
#print axioms Kasumi.PressureWork.lower_pressure
