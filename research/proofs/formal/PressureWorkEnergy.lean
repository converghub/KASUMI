import PressureWorkMesh
import PressureWorkNorms

noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

def energy (p : Vec V) := dot V p (A g p)
def invisible (p : Vec V) := G g p = 0 ∧ S g p = 0

variable (p q : Vec V)

omit [Fintype V] in
theorem constitutive (u f : Vec E) : bil (R g) (W g u) f = dot E u f := by
  rw [bil_sum,dot_sum]
  exact sum_congr rfl (fun e _ => by rw [mem_W,R,inv_mul_cancel_left₀ (g.pos e).ne'])

theorem adjoint (f : Vec E) :
    bil (R g) (J g p) f = dot V p (B g f) := by
  rw [green]
  exact constitutive ..

omit [Fintype V] in
theorem jump_sq : sqN (R g) (J g p) = sqN g.w (G g p) := by
  rw [sqN,J,LinearMap.comp_apply,constitutive]
  exact diag_dot ..

theorem stiffness :
    dot V p (A g q) = bil g.w (G g p) (G g q)+bil g.s p q := by
  rw [applyA,map_add,green,J,LinearMap.comp_apply,W,S,diag_dot,diag_dot]

theorem self_adjoint : dot V p (A g q) = dot V q (A g p) := by
  rw [stiffness,stiffness,commute _ (G g p),commute _ p]

theorem expanded : energy g p = sqN g.w (G g p)+sqN g.s p := stiffness g p p

theorem expandedJ : energy g p = sqN (R g) (J g p)+sqN g.s p := by
  rw [jump_sq,expanded]

theorem energy_nn : 0 ≤ energy g p := by
  rw [expanded]
  exact add_nonneg (sq_nonnegative _ (w_nn g)) (sq_nonnegative _ g.nn)

theorem energy_add :
    energy g (p+q) = energy g p+2*dot V p (A g q)+energy g q := by
  simp only [energy,map_add,LinearMap.add_apply,self_adjoint g q p]
  ring

theorem energy_sub :
    energy g (p-q) = energy g p-2*dot V p (A g q)+energy g q := by
  simp only [energy,map_sub,LinearMap.sub_apply,self_adjoint g q p]
  ring

theorem energy_swap : energy g (p-q) = energy g (q-p) := by
  rw [energy_sub,energy_sub,self_adjoint g p]; ring

theorem kernel : energy g p = 0 ↔ invisible g p := by
  rw [expanded]
  constructor
  · intro h
    have hs := sq_nonnegative p g.nn
    have hw := sq_nonnegative (G g p) (w_nn g)
    constructor
    · by_contra hn
      linarith only [h,hs,sq_pos _ _ g.pos hn]
    funext i
    exact ((null_iff p g.nn).mp (by linarith only [h,hw,hs])) i
  rintro ⟨hg,hs⟩
  rw [hg,sq_origin,zero_add,null_iff p g.nn]
  exact fun i => congrFun hs i

theorem null : A g p = 0 ↔ invisible g p := by
  constructor
  · intro hp
    exact (kernel g p).mp (by rw [energy,hp,map_zero])
  rintro ⟨hg,hs⟩
  rw [applyA,J,LinearMap.comp_apply,hg,map_zero,map_zero,hs,add_zero]

theorem solutions (u : Vec E) (hq : Solves g u q) :
    Solves g u p ↔ invisible g (p-q) := by
  rw [←null,map_sub,sub_eq_zero,Solves,show A g q = B g u from hq]

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.constitutive
#print axioms Kasumi.PressureWork.adjoint
#print axioms Kasumi.PressureWork.jump_sq
#print axioms Kasumi.PressureWork.stiffness
#print axioms Kasumi.PressureWork.self_adjoint
#print axioms Kasumi.PressureWork.expanded
#print axioms Kasumi.PressureWork.expandedJ
#print axioms Kasumi.PressureWork.energy_nn
#print axioms Kasumi.PressureWork.energy_add
#print axioms Kasumi.PressureWork.energy_sub
#print axioms Kasumi.PressureWork.energy_swap
#print axioms Kasumi.PressureWork.kernel
#print axioms Kasumi.PressureWork.null
#print axioms Kasumi.PressureWork.solutions
