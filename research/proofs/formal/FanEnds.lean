import FanWeakContact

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

def externalX (t₀ t₁ ξ : ℝ) :=
  ∫ t in t₀..t₁, rectI R (fun v =>
    stream (ray D) (g L hL i) (value D B v.2 (outerLayer 1) t 2 i) m *
      φ.val ((t,ξ+D*t),v))

def centerX (t₀ t₁ : ℝ) :=
  ∫ t in t₀..t₁, rectI R (fun v =>
    stream (ray D) (g L hL i) (value D B v.2 (middle h α 1) t 0 i) m *
      φ.val ((t,c+D*t),v))

theorem end_transfer (z t : ℝ) :
    stream (ray D) (g L hL i) (value D B z (outerLayer r) t (r*2) i) m =
    stream (ray D) (g L hL i) (value D B z (outerLayer 1) t 2 i) m := by
  have hh := BuriedWeak.contact_transfer m (n:=ray D) ((glue D B z r L hL t 1).front i).1 rfl
  simpa only [one_mul] using hh

theorem end_match (t₀ t₁ : ℝ) :
    boundaryX D c r φ R (flowOn D B L hL i m (outerLayer r)) t₀ t₁ (BuriedWeak.fixed 2) =
      r*externalX D B L hL i m φ R t₀ t₁ (c+r*2) := by
  simp only [boundaryX,BuriedWeak.fixed,rateNormal,zero_mul,sub_zero,flowOn,
    end_transfer,externalX,BuriedWeak.across,lab,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  apply intervalIntegral.integral_congr
  intro y _
  apply intervalIntegral.integral_congr
  intro z _
  dsimp only
  rw [mul_assoc,show c+D*t+r*2=c+r*2+D*t by ring]

theorem center_match (t₀ t₁ : ℝ) :
    boundaryX D c r φ R (flowOn D B L hL i m (middle h α r)) t₀ t₁ (BuriedWeak.fixed 0) =
      r*centerX h D B α c L hL i m φ R t₀ t₁ := by
  have hc (z t : ℝ) := BuriedWeak.contact_transfer m (n:=ray D)
    ((center h D B z α r L hL t 1).front i).1 rfl
  simp only [boundaryX,BuriedWeak.fixed,rateNormal,zero_mul,sub_zero,flowOn,mul_zero,hc,
    centerX,BuriedWeak.across,lab,add_zero,mul_assoc,intervalIntegral.integral_const_mul]

end Kasumi.Fan
#print axioms Kasumi.Fan.end_transfer
#print axioms Kasumi.Fan.end_match
#print axioms Kasumi.Fan.center_match
