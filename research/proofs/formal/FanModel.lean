import FanEntropyFlux
import FanSignalGrad
import FanEdgeChart
import FanInteriorChart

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

open MovingPatch (Slots slot)
open EulerRay (vel temp Rates)
open PhaseDrag (heat lap force)
variable (D B z : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I) (m : Kind)
variable {w : Field} {t x : ℝ}

open Filter Topology

variable (y : ℝ) (A : Atlas w) (ha : Covers D B i A ((t,x),(y,z)))
  (h : Local w t x)
def liftCurrent (A : Atlas w) :=
  fluxChart D (g L hL i) m A.extension A.regular

include ha

theorem gradY :
    partialAt (liftCurrent D L hL i m A).Y ey ((t,x),(y,z)) =
      fluxEntry D B z L hL i m w t x (some (some 0)) := by
  apply (BuriedWeak.y_derivative _ _ _ _ _).unique
  apply (current_y D B z L hL i m y).congr_of_eventuallyEq
  unfold Covers at ha
  have hc : Continuous (fun v : ℝ => ((t,x),(v,z))) := by fun_prop
  exact (ha.comp_tendsto (hc.continuousAt (x:=y))).fun_comp
    (fun q => stream BuriedWeak.yAxis (g L hL i) q m)

theorem gradZ :
    partialAt (liftCurrent D L hL i m A).Z ez ((t,x),(y,z)) =
      fluxEntry D B z L hL i m w t x (some (some 1)) := by
  apply (BuriedWeak.z_derivative _ _ _ _ _).unique
  apply (current_z D B z L hL i m).congr_of_eventuallyEq
  unfold Covers at ha
  have hc : Continuous (fun v : ℝ => ((t,x),(y,v))) := by fun_prop
  exact (ha.comp_tendsto (hc.continuousAt (x:=z))).fun_comp
    (fun q => stream BuriedWeak.zAxis (g L hL i) q m)

include h
theorem gradT :
    partialAt (liftCurrent D L hL i m A).U τ ((t,x),(y,z)) =
      fluxEntry D B z L hL i m w t x none := by
  apply (BuriedWeak.along_t (BuriedWeak.restrict (liftCurrent D L hL i m A).U (y,z))
    (mem_univ t) x).unique
  apply (current_t D B z L hL i m h).congr_of_eventuallyEq
  unfold Covers at ha
  have hc : Continuous (fun v : ℝ => ((v,x),(y,z))) := by fun_prop
  exact (ha.comp_tendsto (hc.continuousAt (x:=t))).fun_comp
    (fun q => stream (EulerRay.time V) (g L hL i) q m)

theorem gradX :
    partialAt (liftCurrent D L hL i m A).F ex ((t,x),(y,z)) =
      fluxEntry D B z L hL i m w t x (some none) := by
  apply (BuriedWeak.along_x (BuriedWeak.restrict (liftCurrent D L hL i m A).F (y,z))
    (mem_univ t) x).unique
  apply (current_x D B z L hL i m h).congr_of_eventuallyEq
  unfold Covers at ha
  have hc : Continuous (fun v : ℝ => ((t,v),(y,z))) := by fun_prop
  exact (ha.comp_tendsto (hc.continuousAt (x:=x))).fun_comp
    (fun q => stream (ray D) (g L hL i) q m)

theorem actual_model (he : Recovered w t) :
    Models (liftCurrent D L hL i m A) (flowOn D B L hL i m w) ((t,x),(y,z)) := by
  have hv : A.extension ((t,x),(y,z)) = value D B z w t x i :=
    Filter.EventuallyEq.eq_of_nhds ha
  constructor
  · simp only [flowOn,liftCurrent,fluxChart,hv]
  · simp only [flowOn,liftCurrent,fluxChart,hv]
  · simp only [flowOn,liftCurrent,fluxChart,hv]
  · simp only [flowOn,liftCurrent,fluxChart,hv]
  simp only [flowOn,currentDiv,gradT D B z L hL i m y A ha h,gradX D B z L hL i m y A ha h,
    gradY D B z L hL i m y A ha,gradZ D B z L hL i m y A ha,
    ←strong_net D B z L hL i m he h,Fintype.sum_option,Fin.sum_univ_two]
  ring

end Kasumi.Fan
#print axioms Kasumi.Fan.gradY
#print axioms Kasumi.Fan.gradZ
#print axioms Kasumi.Fan.gradT
#print axioms Kasumi.Fan.gradX
#print axioms Kasumi.Fan.actual_model
