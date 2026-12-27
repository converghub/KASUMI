import FanWall
import FanWeakLayer
import FanPulse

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

include hr

theorem moving_contact {U W : Field} (e : Wall) (he : e.speed=-1) (v : Cross)
    (hh : Buried.Material (g L hL) (D-r) (value D B v.2 U t (r*e.pos t))
      (value D B v.2 W t (r*e.pos t)))
    (hp : (value D B v.2 U t (r*e.pos t) i).p=(value D B v.2 W t (r*e.pos t) i).p) :
    rateNormal r (flowOn D B L hL i m U) e t v =
      rateNormal r (flowOn D B L hL i m W) e t v := by
  simp only [rateNormal,flowOn,he,BuriedWeak.contact_rate D r _ _ m hr]
  exact congrArg (r * ·) (BuriedWeak.contact_transfer m (n:=ray (D-r)) (hh.front i).1 hp)

theorem front_transfer (t : ℝ) (v : Cross) :
    rateNormal r (flowOn D B L hL i m (inlet h α r)) (BuriedWeak.shock a p) t v -
    rateNormal r (flowOn D B L hL i m (middle h α r)) (BuriedWeak.shock a p) t v =
      pulseRate L i p t m := by
  simp only [rateNormal,flowOn,BuriedWeak.shock,BuriedWeak.shock_rate]
  rw [neg_sub_neg]
  exact pulse_transfer h D B α r L hL i m hr v.2 t

include ht
theorem inner_weak_contact :
    boundaryX D c r φ R (flowOn D B L hL i m (inlet h α r)) t₀ t₁ (contact a p) =
    boundaryX D c r φ R (flowOn D B L hL i m (buffer a p α r)) t₀ t₁ (contact a p) :=
  same_boundary _ _ _ _ _ ht _ _ _ fun t _ v =>
    moving_contact _ _ _ _ _ _ _ hr _ rfl v (inner_contact h D B v.2 α r L hL t) rfl

include hj
theorem edge_weak_contact (p : ℝ) :
    boundaryX D c r φ R (flowOn D B L hL i m (buffer a p α r)) t₀ t₁ movingEdge =
    boundaryX D c r φ R (flowOn D B L hL i m (outerLayer r)) t₀ t₁ movingEdge :=
  same_boundary _ _ _ _ _ ht _ _ _ fun _ h v =>
    moving_contact _ _ _ _ _ _ _ hr _ rfl v (outer_contact (hj h) D B v.2 α r L hL p) rfl

theorem weak_front :
    boundaryX D c r φ R (flowOn D B L hL i m (inlet h α r)) t₀ t₁ (BuriedWeak.shock a p) -
    boundaryX D c r φ R (flowOn D B L hL i m (middle h α r)) t₀ t₁ (BuriedWeak.shock a p) =
      measurePulse D c r φ R t₀ t₁ (BuriedWeak.shock a p) (fun t => pulseRate L i p t m) := by
  apply wall_measure D c r φ R ht
    (Q:=liftCurrent D L hL i m (inletChart D B i h α r))
    (J:=liftCurrent D L hL i m (midChart D B i h α r))
  · intro t h' v
    exact actual_model D B v.2 L hL i m v.1 _ (inlet_covers D B i h (hj h') α r v _)
      (inlet_local h (hj h') α r hr _) (inlet_scale h (hj h') α r)
  · intro t h' v
    have he : 0 ≤ r*(r*core a p t) := by
      rw [←mul_assoc,←sq,hr,one_mul]
      exact (BuriedWeak.ordered h (hj h')).1.le
    exact actual_model D B v.2 L hL i m v.1 _ (mid_covers D B i h (hj h') α r v he)
      (middle_local h (hj h') α r hr _ he) (middle_scale h (hj h') α r)
  exact fun t _ v => front_transfer h D B α r L hL i m hr t v

end Kasumi.Fan
#print axioms Kasumi.Fan.moving_contact
#print axioms Kasumi.Fan.front_transfer
#print axioms Kasumi.Fan.inner_weak_contact
#print axioms Kasumi.Fan.edge_weak_contact
#print axioms Kasumi.Fan.weak_front
