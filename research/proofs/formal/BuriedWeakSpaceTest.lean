import BuriedWeakFubini

/-! Every globally C¹ space-time test is admitted, including tests which do not factor into one-dimensional factors. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
abbrev Event := (ℝ × ℝ) × Cross

structure Test4 where
  val : Event → ℝ
  smooth : ContDiff ℝ 1 val

def τ : Event := ((1,0),(0,0))
def ex : Event := ((0,1),(0,0))
def ey : Event := ((0,0),(1,0))
def ez : Event := ((0,0),(0,1))
def partialAt (φ : Test4) (v : Event) (q : Event) := fderiv ℝ φ.val q v

variable (φ : Test4)

theorem test_cont : Continuous φ.val := φ.smooth.continuous
theorem derivative_cont (v : Event) : Continuous (partialAt φ v) :=
  (φ.smooth.continuous_fderiv le_rfl).clm_apply continuous_const

theorem embedded_grad (A : Event →L[ℝ] ℝ) (u v : ℝ) :
    A ((u,v),(0,0)) = A τ*u+A ex*v := by
  calc
    _ = A (u • τ+v • ex) := by
      congr 1
      simp [τ,ex,Prod.smul_mk,Prod.mk_add_mk]
    _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; ring

def restrict (yz : Cross) : Test where
  val t x := φ.val ((t,x),yz)
  dt t x := partialAt φ τ ((t,x),yz)
  dx t x := partialAt φ ex ((t,x),yz)
  cv _ _ _ := ((test_cont φ).comp (continuous_id.prodMk (continuous_const (y:=yz)))).continuousAt
  ct _ _ _ := ((derivative_cont φ τ).comp
    (continuous_id.prodMk (continuous_const (y:=yz)))).continuousAt
  cx _ _ _ := ((derivative_cont φ ex).comp
    (continuous_id.prodMk (continuous_const (y:=yz)))).continuousAt
  chain := by
    intro a b u v w _ ha hb
    rw [partialAt,partialAt,←embedded_grad]
    exact ((φ.smooth.differentiable le_rfl ((a u,b u),yz)).hasFDerivAt).comp_hasDerivAt
      (f:=fun h => ((a h,b h),yz)) u ((ha.prodMk hb).prodMk (hasDerivAt_const u yz))

theorem y_derivative (t x y z : ℝ) :
    HasDerivAt (fun w => φ.val ((t,x),(w,z))) (partialAt φ ey ((t,x),(y,z))) y :=
  ((φ.smooth.differentiable le_rfl ((t,x),(y,z))).hasFDerivAt).comp_hasDerivAt
    (f:=fun w => ((t,x),(w,z))) y
    ((hasDerivAt_const y (t,x)).prodMk ((hasDerivAt_id' y).prodMk (hasDerivAt_const y z)))

theorem z_derivative (t x y z : ℝ) :
    HasDerivAt (fun w => φ.val ((t,x),(y,w))) (partialAt φ ez ((t,x),(y,z))) z :=
  ((φ.smooth.differentiable le_rfl ((t,x),(y,z))).hasFDerivAt).comp_hasDerivAt
    (f:=fun w => ((t,x),(y,w))) z
    ((hasDerivAt_const z (t,x)).prodMk ((hasDerivAt_const z y).prodMk (hasDerivAt_id' z)))

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.test_cont
#print axioms Kasumi.BuriedWeak.derivative_cont
#print axioms Kasumi.BuriedWeak.embedded_grad
#print axioms Kasumi.BuriedWeak.y_derivative
#print axioms Kasumi.BuriedWeak.z_derivative
