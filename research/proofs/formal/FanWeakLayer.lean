import FanModel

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

def slabIdentity (t₀ t₁ : ℝ) (l u : Wall) (w : Field) :=
  let C := flowOn D B L hL i m w
  weakTerm D c r φ R C t₀ t₁ l u = boundaryX D c r φ R C t₀ t₁ u -
    boundaryX D c r φ R C t₀ t₁ l

include hr ht hj

theorem core_weak :
    slabIdentity D B c r L hL i m φ R t₀ t₁ (BuriedWeak.fixed 0) (BuriedWeak.shock a p)
      (middle h α r) := by
  apply weak_region _ _ _ _ _ (liftCurrent D L hL i m (midChart D B i h α r))
    _ _ _ ht (fun t h' => (BuriedWeak.ordered h (hj h')).1.le) _ hr
  intro t h' x hx v
  have he : 0 ≤ r*(r*x) := by rw [←mul_assoc,←sq,hr,one_mul]; exact hx.1
  exact actual_model D B v.2 L hL i m v.1 _ (mid_covers D B i h (hj h') α r v he)
    (middle_local h (hj h') α r hr _ he) (middle_scale h (hj h') α r)

theorem inlet_weak :
    slabIdentity D B c r L hL i m φ R t₀ t₁ (BuriedWeak.shock a p) (contact a p)
      (inlet h α r) := by
  apply weak_region _ _ _ _ _ (liftCurrent D L hL i m (inletChart D B i h α r))
    _ _ _ ht (fun t h' => (BuriedWeak.ordered h (hj h')).2.1.le) _ hr
  intro t h' x _ v
  exact actual_model D B v.2 L hL i m v.1 _ (inlet_covers D B i h (hj h') α r v _)
    (inlet_local h (hj h') α r hr _) (inlet_scale h (hj h') α r)

include h
theorem buffer_weak :
    slabIdentity D B c r L hL i m φ R t₀ t₁ (contact a p) movingEdge (buffer a p α r) := by
  apply weak_region _ _ _ _ _ (liftCurrent D L hL i m (bufferChart D B i α r a p))
    _ _ _ ht (fun t h' => (BuriedWeak.ordered h (hj h')).2.2.1.le) _ hr
  intro t h' x _ v
  exact actual_model D B v.2 L hL i m v.1 _ (buffer_covers D B i h (hj h') α r v _)
    (buffer_local h (hj h') α r hr _) (buffer_scale (hj h') α r p)

theorem edge_weak :
    slabIdentity D B c r L hL i m φ R t₀ t₁ movingEdge (BuriedWeak.fixed 2) (outerLayer r) := by
  apply weak_region _ _ _ _ _ (liftCurrent D L hL i m (edgeChart D B i r))
    _ _ _ ht (fun t h' => (BuriedWeak.ordered h (hj h')).2.2.2.le) _ hr
  intro t h' x _ v
  exact actual_model D B v.2 L hL i m v.1 _ (edge_covers D B i (hj h') r v _)
    (outer_local (hj h') r hr _) (outer_scale (hj h') r)

end Kasumi.Fan
#print axioms Kasumi.Fan.core_weak
#print axioms Kasumi.Fan.inlet_weak
#print axioms Kasumi.Fan.buffer_weak
#print axioms Kasumi.Fan.edge_weak
