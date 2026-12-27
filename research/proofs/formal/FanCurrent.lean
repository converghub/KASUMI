import FanVerified
import BuriedWeakGate

/-! General time and normal fluxes in a moving slab, with two independent transverse fluxes. -/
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

structure Current where
  U : Test4
  F : Test4
  Y : Test4
  Z : Test4

def planarFlux (Q : Current) (v : Cross) : BuriedWeak.Flow where
  U := (BuriedWeak.restrict Q.U v).val
  F := (BuriedWeak.restrict Q.F v).val
  S t x := (BuriedWeak.restrict Q.U v).dt t x + (BuriedWeak.restrict Q.F v).dx t x

theorem planarSolves (Q : Current) (v : Cross) :
    BuriedWeak.Solves univ (planarFlux Q v) :=
  ⟨BuriedWeak.restrict Q.U v,BuriedWeak.restrict Q.F v,rfl,rfl,fun _ _ _ => rfl⟩

variable (D c r : ℝ) (φ : Test4) (R : Rect) (Q : Current)
variable {t₀ t₁ : ℝ} (l u : Wall)

def basic (v : Cross) := BuriedWeak.integrand D c r (BuriedWeak.restrict φ v) (planarFlux Q v)

def traceT (v : Cross) (t x : ℝ) :=
  Q.U.val ((t,r*x),v) * φ.val ((t,lab D c r t x),v)

def traceX (l : Wall) (v : Cross) (t : ℝ) :=
  (r*Q.F.val ((t,r*l.pos t),v) - l.speed*Q.U.val ((t,r*l.pos t),v)) *
    φ.val ((t,lab D c r t (l.pos t)),v)

theorem basic_cont : Continuous (fun q : (Cross × ℝ) × ℝ =>
    basic D c r φ Q q.1.1 q.1.2 q.2) := by
  let f := fun q : (Cross × ℝ) × ℝ => ((q.1.2,r*q.2),q.1.1)
  let g := fun q : (Cross × ℝ) × ℝ => ((q.1.2,lab D c r q.1.2 q.2),q.1.1)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g lab; fun_prop
  have hu := (test_cont Q.U).comp hf
  have hq := (test_cont Q.F).comp hf
  exact ((hu.mul ((derivative_cont φ τ).comp hg)).add
      ((hq.add (continuous_const.mul hu)).mul ((derivative_cont φ ex).comp hg))).add
    ((((derivative_cont Q.U τ).comp hf).add ((derivative_cont Q.F ex).comp hf)).mul
      ((test_cont φ).comp hg))

theorem traceT_cont (t : ℝ) : Continuous (Function.uncurry (fun v x => traceT D c r φ Q v t x)) := by
  have hf : Continuous (fun q : Cross × ℝ => ((t,r*q.2),q.1)) := by fun_prop
  have hg : Continuous (fun q : Cross × ℝ => ((t,lab D c r t q.2),q.1)) := by unfold lab; fun_prop
  exact ((test_cont Q.U).comp hf).mul ((test_cont φ).comp hg)

theorem traceX_cont : Continuous (Function.uncurry (traceX D c r φ Q l)) := by
  have hl := BuriedWeak.wall_cont l
  have hf : Continuous (fun q : Cross × ℝ => ((q.2,r*l.pos q.2),q.1)) := by fun_prop
  have hg : Continuous (fun q : Cross × ℝ => ((q.2,lab D c r q.2 (l.pos q.2)),q.1)) := by
    unfold lab; fun_prop
  exact ((continuous_const.mul ((test_cont Q.F).comp hf)).sub
    (continuous_const.mul ((test_cont Q.U).comp hf))).mul ((test_cont φ).comp hg)

end Kasumi.Fan
#print axioms Kasumi.Fan.planarSolves
#print axioms Kasumi.Fan.basic_cont
#print axioms Kasumi.Fan.traceT_cont
#print axioms Kasumi.Fan.traceX_cont
