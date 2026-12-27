import FanTransport
import FanSideFTC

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

variable (D c r : ℝ) (φ : Test4) (R : Rect) (Q : Current)
variable {t₀ t₁ : ℝ} (l u : Wall)

structure FluxEval where
  U : Event → ℝ
  F : Event → ℝ
  Y : Event → ℝ
  Z : Event → ℝ
  rhs : Event → ℝ

def currentDiv (e : Event) :=
  partialAt Q.U τ e+partialAt Q.F ex e + partialAt Q.Y ey e + partialAt Q.Z ez e

structure Models (Q : Current) (C : FluxEval) (e : Event) : Prop where
  time : C.U e=Q.U.val e
  front : C.F e=Q.F.val e
  y : C.Y e=Q.Y.val e
  z : C.Z e=Q.Z.val e
  rhs : C.rhs e=currentDiv Q e

variable (C : FluxEval) (t x : ℝ)

def volumeTerm (v : Cross) :=
  let e : Event := ((t,r*x),v)
  let E : Event := ((t,lab D c r t x),v)
  C.U e*partialAt φ τ E + (C.F e+D*C.U e)*partialAt φ ex E +
    C.Y e*partialAt φ ey E + C.Z e*partialAt φ ez E + C.rhs e*φ.val E

def testedVolume :=
  rectI R (volumeTerm D c r φ C t x) -
    jumpY R (fun v => C.Y ((t,r*x),v) * φ.val ((t,lab D c r t x),v)) -
    jumpZ R (fun v => C.Z ((t,r*x),v) * φ.val ((t,lab D c r t x),v))

theorem tested_equiv (hm : ∀ v, Models Q C ((t,r*x),v)) :
    testedVolume D c r φ R C t x = rectI R (fun v => basic D c r φ Q v t x) := by
  have hc : Continuous (fun v => basic D c r φ Q v t x) :=
    (basic_cont D c r φ Q).comp ((continuous_id.prodMk (continuous_const (y:=t))).prodMk
      (continuous_const (y:=x)))
  have hd := sideDerivative_cont Q.Y φ t (r*x) (lab D c r t x) ey
  have he := sideDerivative_cont Q.Z φ t (r*x) (lab D c r t x) ez
  have hv := across_eq R (f:=volumeTerm D c r φ C t x)
    (g:=fun v => basic D c r φ Q v t x + sideDerivative Q.Y φ t (r*x) (lab D c r t x) ey v +
      sideDerivative Q.Z φ t (r*x) (lab D c r t x) ez v) (by
      intro v
      simp only [volumeTerm,(hm v).time,(hm v).front,(hm v).y,(hm v).z,(hm v).rhs,
        currentDiv,basic,BuriedWeak.integrand,planarFlux,BuriedWeak.restrict,sideDerivative]
      ring)
  have hy (v : Cross) := (hm v).y
  have hz (v : Cross) := (hm v).z
  rw [testedVolume,hv,across_add R (hc.add hd) he,across_add R hc hd,byY,byZ]
  simp only [hy,hz]
  unfold productAt
  ring

end Kasumi.Fan
#print axioms Kasumi.Fan.tested_equiv
