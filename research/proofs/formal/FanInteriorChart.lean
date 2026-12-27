import FanAtlas
import FanExterior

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

open Filter Topology
variable (D B : ℝ) (i : I)
variable {a : Range} {p t x : ℝ} (h : Admits a p) (ht : t ∈ times a)
variable (α r : ℝ) (v : Cross)

def midChart : Atlas (middle h α r) :=
  quietAtlas D B i r (rho_post (strong h)) (Buried.positive h) 0 0 (α*compressed p)
    _ _ (safeHot_C1 a p r)

def inletChart : Atlas (inlet h α r) :=
  quietAtlas D B i r (rho_pre (strong h)) zero_lt_one (-r)
    (α*r*(compressed p-upstream p)*core a p 0) (α*upstream p)
    _ _ (safeCold_C1 a p (preT p))

def bufferChart (a : Range) (p : ℝ) : Atlas (buffer a p α r) :=
  quietAtlas D B i r (guard_pos a) zero_lt_one (-r) (α*r*(load a-guard a)) (α*guard a)
    _ _ (safeCold_C1 a p (1/guard a))

include ht
theorem mid_covers (hx : 0 ≤ r*x) :
    Covers D B i (midChart D B i h α r) ((t,x),v) := by
  have hg := safeHot_near (e:=((t,x),v)) h r ht hx
  have hs : 1/8 < safeHot a p r ((t,x),v) := by
    rw [hg.self_of_nhds]
    exact lt_of_lt_of_le (by norm_num) (hot_floor h ht hx)
  exact quiet_covers D B i r _ _ _ _ _ _ _ _ _ (safeHot_C1 a p r) ht.1 hs hg

theorem inlet_covers (x : ℝ) :
    Covers D B i (inletChart D B i h α r) ((t,x),v) := by
  have hs := safeCold_high (e:=((t,x),v)) h ht (preT_pos h) (preT_bound h)
  exact quiet_covers D B i r _ _ _ _ _ _ _ _ _ (safeCold_C1 a p (preT p)) ht.1 hs
    ((span_near (q:=((t,x),v)) ht.1).mono fun _ hy => safeCold_eq hy)

include h in
theorem buffer_covers (x : ℝ) :
    Covers D B i (bufferChart D B i α r a p) ((t,x),v) := by
  have hs := safeCold_high (e:=((t,x),v)) h ht (θ_guard a) (guard_bound a)
  exact quiet_covers D B i r _ _ _ _ _ _ _ _ _ (safeCold_C1 a p (1/guard a)) ht.1 hs
    ((span_near (q:=((t,x),v)) ht.1).mono fun _ hy => safeCold_eq hy)

end Kasumi.Fan
#print axioms Kasumi.Fan.mid_covers
#print axioms Kasumi.Fan.inlet_covers
#print axioms Kasumi.Fan.buffer_covers
