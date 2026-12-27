import PressureWorkVectors

/-! Each oriented edge is counted once. Loops and parallel edges are permitted. Positive weights can be arbitrary and all storage weights may vanish. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical

structure Mesh (V E : Type*) where
  src : E → V
  dst : E → V
  w : Vec E
  s : Vec V
  pos : ∀ e, 0 < w e
  nn : ∀ i, 0 ≤ s i

variable {V E : Type*} (g : Mesh V E)

def degreeWeight (e : E) (i : V) : ℝ :=
  (if g.dst e = i then 1 else 0) - (if g.src e = i then 1 else 0)
def G : Vec V →ₗ[ℝ] Vec E where
  toFun p e := p (g.dst e)-p (g.src e)
  map_add' p q := by ext; simp [add_sub_add_comm]
  map_smul' c p := by ext; simp [mul_sub]

def W := diagonal g.w
def S := diagonal g.s
def R (e : E) := (g.w e)⁻¹
def J := (W g).comp (G g)

theorem grad (p : Vec V) (e : E) : G g p e = p (g.dst e)-p (g.src e) := rfl
theorem mem_W (u : Vec E) (e : E) : W g u e = g.w e*u e := rfl
theorem mem_S (p : Vec V) (i : V) : S g p i = g.s i*p i := rfl
theorem mem_J (p : Vec V) (e : E) : J g p e = g.w e*G g p e := rfl
theorem grad_const (c : ℝ) : G g (fun _ => c) = 0 := by funext; simp [grad]
theorem R_pos (e : E) : 0 < R g e := inv_pos.mpr (g.pos e)
theorem R_nn (e : E) : 0 ≤ R g e := (R_pos g e).le
theorem w_nn (e : E) : 0 ≤ g.w e := (g.pos e).le

variable [Fintype E]

def B : Vec E →ₗ[ℝ] Vec V where
  toFun f i := ∑ e, degreeWeight g e i * f e
  map_add' u v := by ext; simp [mul_add,sum_add_distrib]
  map_smul' c u := by ext; simp [mul_sum,mul_left_comm]
def A : Vec V →ₗ[ℝ] Vec V := (B g).comp (J g)+S g
def corrected (u : Vec E) (p : Vec V) := u-J g p
def defect (u : Vec E) (p : Vec V) (f : Vec E) := f-u+J g p
def balance (p : Vec V) (f : Vec E) := B g f-S g p
def residual (u : Vec E) (p : Vec V) := B g u-A g p
def Solves (u : Vec E) (p : Vec V) := A g p = B g u

theorem net (f : Vec E) (i : V) : B g f i = ∑ e, degreeWeight g e i*f e := rfl
theorem applyA (p : Vec V) : A g p = B g (J g p)+S g p := rfl
theorem balanced (u : Vec E) (p : Vec V) :
    Solves g u p ↔ B g (corrected g u p) = S g p := by
  rw [Solves,applyA,corrected,map_sub,sub_eq_iff_eq_add',eq_comm]
theorem pressure_residual (u : Vec E) (p : Vec V) (f : Vec E) :
    residual g u p = balance g p f - B g (defect g u p f) := by
  rw [residual,balance,defect,applyA,map_add,map_sub]
  abel

variable [Fintype V]

theorem green (p : Vec V) (f : Vec E) :
    dot V p (B g f) = dot E (G g p) f := by
  rw [dot_sum,dot_sum]
  simp only [net,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [degreeWeight,sub_mul,mul_sub,ite_mul,mul_ite,zero_mul,mul_zero,one_mul,
    sum_sub_distrib,grad]
  simp [sub_mul]

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.grad
#print axioms Kasumi.PressureWork.mem_W
#print axioms Kasumi.PressureWork.mem_S
#print axioms Kasumi.PressureWork.mem_J
#print axioms Kasumi.PressureWork.grad_const
#print axioms Kasumi.PressureWork.R_pos
#print axioms Kasumi.PressureWork.R_nn
#print axioms Kasumi.PressureWork.w_nn
#print axioms Kasumi.PressureWork.net
#print axioms Kasumi.PressureWork.applyA
#print axioms Kasumi.PressureWork.balanced
#print axioms Kasumi.PressureWork.pressure_residual
#print axioms Kasumi.PressureWork.green
