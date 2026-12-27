import FanEulerian

/-! One Eulerian field, all fifteen conservation equations, three internal-energy balances, and three entropy balances with a positive singular part. No homogeneity restriction on the four-variable test. -/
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

include ht hj
theorem weak_balance :
    testLab D B α L hL i m φ R T ξ t₀ t₁ + stockLab D B α L hL i m φ R T ξ t₀ +
      pulseTrain D L i m φ R T ξ t₀ t₁ =
    stockLab D B α L hL i m φ R T ξ t₁ + netEnds D B L hL i m φ R T ξ t₀ t₁ := by
  linear_combination lab_identity D B α L hL i m φ R ht hj T ξ +
    weak_train D B α L hL i m φ R ht hj T ξ

theorem eulerian_conservation (hc : conservative m) :
    testLab D B α L hL i m φ R T ξ t₀ t₁ + stockLab D B α L hL i m φ R T ξ t₀ =
    stockLab D B α L hL i m φ R T ξ t₁ + netEnds D B L hL i m φ R T ξ t₀ t₁ := by
  simpa only [conserved_pulses D L i m φ R T ξ hc,add_zero] using
    weak_balance D B α L hL i m φ R ht hj T ξ

theorem eulerian_internal :
    testLab D B α L hL i .internal φ R T ξ t₀ t₁ + stockLab D B α L hL i .internal φ R T ξ t₀ +
      (pulses D φ R T ξ t₀ t₁ (revHeat L i) + pulses D φ R T ξ t₀ t₁ (irrHeat i)) =
    stockLab D B α L hL i .internal φ R T ξ t₁ +
      netEnds D B L hL i .internal φ R T ξ t₀ t₁ := by
  rw [←internal_pulses]
  exact weak_balance D B α L hL i .internal φ R ht hj T ξ

theorem eulerian_entropy (hp : ∀ e, 0 ≤ φ.val e) :
    testLab D B α L hL i .entropy φ R T ξ t₀ t₁ + stockLab D B α L hL i .entropy φ R T ξ t₀ ≤
    stockLab D B α L hL i .entropy φ R T ξ t₁ +
      netEnds D B L hL i .entropy φ R T ξ t₀ t₁ := by
  rw [←weak_balance D B α L hL i .entropy φ R ht hj T ξ]
  exact le_add_of_nonneg_right (entropy_pulses D L i φ R ht T ξ hp)

end Kasumi.Fan
#print axioms Kasumi.Fan.weak_balance
#print axioms Kasumi.Fan.eulerian_conservation
#print axioms Kasumi.Fan.eulerian_internal
#print axioms Kasumi.Fan.eulerian_entropy
