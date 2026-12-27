import FanPhysicalFlux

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

theorem current_t (h : Local w t x) :
    HasDerivAt (fun v => stream (EulerRay.time V) (g L hL i) (value D B z w v x i) m)
      (fluxEntry D B z L hL i m w t x none) t := by
  simp only [fluxEntry,if_true,slot]
  apply differentiate_stream m (time_flux D B z w t x L hL h i)
  · convert ((h.base.density.mul (Buried.density_change h.allowed)).const_mul (j i)) using 1
    simp only [value,state,density]
    ring
  convert (((Buried.density_change h.allowed).const_mul w.base.p).const_mul (j i)) using 1
  simp only [value,state,pressure]
  ring

theorem current_x (h : Local w t x) :
    HasDerivAt (fun v => stream (ray D) (g L hL i) (value D B z w t v i) m)
      (fluxEntry D B z L hL i m w t x (some none)) x := by
  rw [←BuriedWeak.moving_axis D t]
  exact differentiate_stream m (along_flux D B z w t x L hL h i)
    (hasDerivAt_const _ _) (hasDerivAt_const _ _)

theorem cross_current (d : A) :
    HasDerivAt
      (fun l => stream ((frame (planar D)).tangent d) (g L hL i) (across D B z w t x d l i) m)
      (fluxEntry D B z L hL i m w t x (some (some d))) 0 := by
  have hh := differentiate_stream m (cross_flux D B z w t x L hL d i)
    (hasDerivAt_const _ _) (hasDerivAt_const _ _)
  rw [same] at hh
  exact hh

theorem current_y (y : ℝ) :
    HasDerivAt (fun _ => stream BuriedWeak.yAxis (g L hL i) (value D B z w t x i) m)
      (fluxEntry D B z L hL i m w t x (some (some 0))) y := by
  have hh := cross_current (w:=w) (t:=t) (x:=x) D B z L hL i m 0
  have he : (frame (planar D)).tangent 0 = BuriedWeak.yAxis := by
    simp [frame,ShearLift.axis,ShearLift.yAxis,ShearLift.vec,planar,BuriedWeak.yAxis]
  rw [he] at hh
  simp only [across,if_true] at hh
  rw [hh.unique (hasDerivAt_const _ _)]
  exact hasDerivAt_const _ _

theorem current_z :
    HasDerivAt (fun v => stream BuriedWeak.zAxis (g L hL i) (value D B v w t x i) m)
      (fluxEntry D B z L hL i m w t x (some (some 1))) z := by
  have hh := cross_current (w:=w) (t:=t) (x:=x) D B z L hL i m 1
  have he : (frame (planar D)).tangent 1 = BuriedWeak.zAxis := by
    simp [frame,ShearLift.axis,ShearLift.yAxis,ShearLift.vec,planar,BuriedWeak.zAxis]
  rw [he] at hh
  have hx := (hasDerivAt_id' z).sub_const z
  rw [←sub_self z] at hh
  convert hh.comp (h:=fun x => x-z) z hx using 1
  · funext v
    simp only [Function.comp_apply,across,if_neg (by decide : (1:A)≠0),add_sub_cancel]
  simp

end Kasumi.Fan
#print axioms Kasumi.Fan.current_t
#print axioms Kasumi.Fan.current_x
#print axioms Kasumi.Fan.cross_current
#print axioms Kasumi.Fan.current_y
#print axioms Kasumi.Fan.current_z
