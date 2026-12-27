import FanDomain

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

variable {a : Range} {p t : ℝ} (h : Admits a p)
variable (D B α c r : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I) (m : Kind)
variable (φ : Test4) (R : Rect)
variable {t₀ t₁ : ℝ} (hr : r^2=1) (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)

open Buried (Train)
open BuriedWeak (Index site finish ok conservative)
variable (T : Train a) (ξ : ℝ)

open BuriedWeak (IntegralAt integral_congr_on bridge shifted reflected boundary)

def volumeLab (C : FluxEval) (t X x : ℝ) (v : Cross) :=
  let e : Event := ((t,x),v)
  let E : Event := ((t,X),v)
  C.U e*partialAt φ τ E + (C.F e+D*C.U e)*partialAt φ ex E +
    C.Y e*partialAt φ ey E + C.Z e*partialAt φ ez E + C.rhs e*φ.val E

def kernelLab (C : FluxEval) (b : Bool) (t X x : ℝ) :=
  if b then
    rectI R (volumeLab D φ C t X x) -
      jumpY R (fun v => C.Y ((t,x),v) * φ.val ((t,X),v)) -
      jumpZ R (fun v => C.Z ((t,x),v) * φ.val ((t,X),v))
  else rectI R (fun v => C.U ((t,x),v) * φ.val ((t,X),v))

def readSlab (C : FluxEval) : Density2 :=
  fun b t x => kernelLab D φ R C b t (lab D c r t x) (r*x)

def extendedSlab (Q : Current) : Density2 :=
  fun b t x => if b then rectI R (fun v => basic D c r φ Q v t x)
    else rectI R (fun v => traceT D c r φ Q v t x)

theorem readSlab_eq (C : FluxEval) (l u : Wall) (t₀ t₁ : ℝ) :
    timeNet l.pos u.pos (readSlab D c r φ R C) t₀ t₁ =
      weakTerm D c r φ R C t₀ t₁ l u := rfl

theorem spatial_equiv (Q : Current) (C : FluxEval) (b : Bool) (t x : ℝ)
    (hm : ∀ v, Models Q C ((t,r*x),v)) :
    readSlab D c r φ R C b t x = extendedSlab D c r φ R Q b t x := by
  cases b
  · simp only [readSlab,kernelLab,extendedSlab,Bool.false_eq_true,if_false]
    apply across_eq
    intro v
    rw [(hm v).time]
    rfl
  exact tested_equiv D c r φ R Q C t x hm

theorem extended_cont (Q : Current) (b : Bool) (t : ℝ) :
    Continuous (extendedSlab D c r φ R Q b t) := by
  cases b
  · exact BuriedWeak.across_cont R (f:=fun x v => traceT D c r φ Q v t x)
      ((traceT_cont D c r φ Q t).comp (continuous_snd.prodMk continuous_fst))
  exact BuriedWeak.across_cont R (f:=fun x v => basic D c r φ Q v t x)
    ((basic_cont D c r φ Q).comp
      ((continuous_snd.prodMk (continuous_const (y:=t))).prodMk continuous_fst))

theorem extended_time_cont (Q : Current) (l u : Wall) :
    Continuous (sliceD l.pos u.pos (extendedSlab D c r φ R Q) true) := by
  apply BuriedWeak.varying (f:=extendedSlab D c r φ R Q true)
    (BuriedWeak.wall_cont l) (BuriedWeak.wall_cont u)
  exact BuriedWeak.across_cont R (f:=fun q : ℝ × ℝ => fun v => basic D c r φ Q v q.1 q.2)
    ((basic_cont D c r φ Q).comp
      ((continuous_snd.prodMk continuous_fst.fst).prodMk continuous_fst.snd))

end Kasumi.Fan
#print axioms Kasumi.Fan.readSlab_eq
#print axioms Kasumi.Fan.spatial_equiv
#print axioms Kasumi.Fan.extended_cont
#print axioms Kasumi.Fan.extended_time_cont
