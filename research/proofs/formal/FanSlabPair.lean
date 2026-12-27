import FanEnds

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

def halfWeak (t₀ t₁ : ℝ) :=
  let W := fun w => weakTerm D c r φ R (flowOn D B L hL i m w) t₀ t₁
  W (middle h α r) (BuriedWeak.fixed 0) (BuriedWeak.shock a p) +
    W (inlet h α r) (BuriedWeak.shock a p) (contact a p) +
    W (buffer a p α r) (contact a p) movingEdge + W (outerLayer r) movingEdge (BuriedWeak.fixed 2)

def bothWeak (t₀ t₁ : ℝ) :=
  halfWeak h D B α c 1 L hL i m φ R t₀ t₁ + halfWeak h D B α c (-1) L hL i m φ R t₀ t₁

def bothPulse (t₀ t₁ : ℝ) (a : Range) (p : ℝ) :=
  measurePulse D c 1 φ R t₀ t₁ (BuriedWeak.shock a p) (fun t => pulseRate L i p t m) +
  measurePulse D c (-1) φ R t₀ t₁ (BuriedWeak.shock a p) (fun t => pulseRate L i p t m)

include ht hj
include hr in
theorem half_weak :
    halfWeak h D B α c r L hL i m φ R t₀ t₁ +
      measurePulse D c r φ R t₀ t₁ (BuriedWeak.shock a p) (fun t => pulseRate L i p t m) =
    r*externalX D B L hL i m φ R t₀ t₁ (c+r*2) - r*centerX h D B α c L hL i m φ R t₀ t₁ := by
  have h₁ := core_weak h D B α c r L hL i m φ R hr ht hj
  have h₂ := inlet_weak h D B α c r L hL i m φ R hr ht hj
  have h₃ := buffer_weak h D B α c r L hL i m φ R hr ht hj
  have h₄ := edge_weak h D B c r L hL i m φ R hr ht hj
  simp only [slabIdentity] at h₁ h₂ h₃ h₄
  simp only [halfWeak,h₁,h₂,h₃,h₄,end_match,center_match,
    ←weak_front h D B α c r L hL i m φ R hr ht hj,
    inner_weak_contact h D B α c r L hL i m φ R hr ht,
    edge_weak_contact D B α c r L hL i m φ R hr ht hj]
  ring

theorem pair_weak :
    bothWeak h D B α c L hL i m φ R t₀ t₁ + bothPulse D c L i m φ R t₀ t₁ a p =
      externalX D B L hL i m φ R t₀ t₁ (c+2) - externalX D B L hL i m φ R t₀ t₁ (c-2) := by
  have hh := half_weak h D B α c 1 L hL i m φ R (by norm_num) ht hj
  have hk := half_weak h D B α c (-1) L hL i m φ R (by norm_num) ht hj
  simp only [one_mul,neg_one_mul,←sub_eq_add_neg] at hh hk
  unfold bothWeak bothPulse
  linear_combination hh + hk

end Kasumi.Fan
#print axioms Kasumi.Fan.half_weak
#print axioms Kasumi.Fan.pair_weak
