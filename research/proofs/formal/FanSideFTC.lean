import FanCurrent

noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord

open BuriedWeak (Test4 Event Cross Rect Wall τ ex ey ez partialAt test_cont derivative_cont
  twoD lab weak_strip across_sub across_add across_interval across_moving across_eq
  ray yAxis zAxis stream Kind times fixed shock contact movingEdge)
open EulerRay (Axis)
open StiffPhase (EOS)
local notation "rectI" => BuriedWeak.across

variable (J φ : Test4) (R : Rect) (t x X : ℝ)

def productAt (v : Cross) := J.val ((t,x),v) * φ.val ((t,X),v)
def sideDerivative (e : Event) (v : Cross) :=
  partialAt J e ((t,x),v) * φ.val ((t,X),v) + J.val ((t,x),v) * partialAt φ e ((t,X),v)

def jumpY (f : Cross → ℝ) := ∫ z in R.z₀..R.z₁, f (R.y₁,z) - f (R.y₀,z)
def jumpZ (f : Cross → ℝ) := ∫ y in R.y₀..R.y₁, f (y,R.z₁) - f (y,R.z₀)

theorem sideDerivative_cont (e : Event) : Continuous (sideDerivative J φ t x X e) := by
  have hf := (continuous_const (y:=(t,x))).prodMk (continuous_id (X:=Cross))
  have hg := (continuous_const (y:=(t,X))).prodMk (continuous_id (X:=Cross))
  exact (((derivative_cont J e).comp hf).mul ((test_cont φ).comp hg)).add
    (((test_cont J).comp hf).mul ((derivative_cont φ e).comp hg))

theorem byY : rectI R (sideDerivative J φ t x X ey) = jumpY R (productAt J φ t x X) := by
  have hc := sideDerivative_cont J φ t x X ey
  rw [BuriedWeak.across,Rectangle.swap R.hy R.hz
    (P:=fun y z => sideDerivative J φ t x X ey (y,z)) hc.continuousOn]
  apply intervalIntegral.integral_congr
  intro z _
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun y => productAt J φ t x X (y,z))
    (fun y _ => (BuriedWeak.y_derivative J t x y z).mul (BuriedWeak.y_derivative φ t X y z))
    ((hc.comp (continuous_id.prodMk (continuous_const (y:=z)))).intervalIntegrable _ _)

theorem byZ : rectI R (sideDerivative J φ t x X ez) = jumpZ R (productAt J φ t x X) := by
  have hc := sideDerivative_cont J φ t x X ez
  apply intervalIntegral.integral_congr
  intro y _
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun z => productAt J φ t x X (y,z))
    (fun z _ => (BuriedWeak.z_derivative J t x y z).mul (BuriedWeak.z_derivative φ t X y z))
    ((hc.comp ((continuous_const (y:=y)).prodMk continuous_id)).intervalIntegrable _ _)

end Kasumi.Fan
#print axioms Kasumi.Fan.sideDerivative_cont
#print axioms Kasumi.Fan.byY
#print axioms Kasumi.Fan.byZ
