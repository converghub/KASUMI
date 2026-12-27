import BuriedWeakZero

/-! Entropy is physical entropy. With this sign convention its distributional divergence is a nonnegative functional on the test cone. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

open MeasureTheory
variable (P : Setup) (T : Train a) (ξ : ℝ)

variable (i : I) (m : Kind) (φ : Test4) (B : Rect)

def entropyProduction (t₀ t₁ : ℝ) :=
  fromBulk P T ξ i .entropy φ B t₀ t₁ + singular P φ B T ξ t₀ t₁ (generated i)

variable {P T ξ φ B} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)
    (hp : PositiveOn P T ξ φ B t₀ t₁)
include ht hp

theorem bulk_entropy_nonnegative : 0 ≤ fromBulk P T ξ i .entropy φ B t₀ t₁ := by
  apply intervalIntegral.integral_nonneg ht
  intro t h
  apply intervalIntegral.integral_nonneg (width_nonnegative P T ξ t)
  intro X hX
  apply across_nonneg
  intro y hy z hz
  exact mul_nonneg (source_nonnegative P i z) (hp t h X (y,z) ⟨hX,hy,hz⟩)

include hj
theorem production_nonnegative : 0 ≤ entropyProduction P T ξ i φ B t₀ t₁ :=
  add_nonneg (bulk_entropy_nonnegative i ht hp) (entropy_sheets P T ξ i φ B ht hj hp)

variable (hc : Continuous P.b) (hz : ZeroTrace P T ξ φ B t₀ t₁)
include hc

omit hp in
theorem entropy_balance (T : Train a) (ξ : ℝ) (φ : Test4) (B : Rect) :
    transported4 P T ξ i .entropy φ B t₀ t₁ + stock P T ξ i .entropy φ B t₀ +
      entropyProduction P T ξ i φ B t₀ t₁ =
      stock P T ξ i .entropy φ B t₁ + throughEnds P i .entropy φ B T ξ t₀ t₁ +
        sides P T ξ i .entropy φ B t₀ t₁ := by
  have h := weak_balance T ξ i .entropy φ B hc ht hj
  rw [separate_sources T ξ i .entropy φ B hc ht hj] at h
  simp only [entropyProduction,pulses,atom] at *
  linear_combination h

theorem entropy_inequality :
    transported4 P T ξ i .entropy φ B t₀ t₁ + stock P T ξ i .entropy φ B t₀ ≤
      stock P T ξ i .entropy φ B t₁ + throughEnds P i .entropy φ B T ξ t₀ t₁ +
        sides P T ξ i .entropy φ B t₀ t₁ := by
  rw [←entropy_balance i ht hj hc T ξ φ B]
  exact le_add_of_nonneg_right (production_nonnegative i ht hj hp)

include hz
omit hp in
theorem entropy_measure :
    transported4 P T ξ i .entropy φ B t₀ t₁ = -entropyProduction P T ξ i φ B t₀ t₁ := by
  have h := entropy_balance i ht hj hc T ξ φ B
  rw [caps_zero i .entropy hz (.inl rfl),caps_zero i .entropy hz (.inr rfl),
    ends_zero i .entropy ht hz,sides_zero i .entropy ht hz,add_zero,add_zero,add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem interior_entropy :
    transported4 P T ξ i .entropy φ B t₀ t₁ ≤ 0 := by
  rw [entropy_measure i ht hj hc hz]
  exact neg_nonpos.mpr (production_nonnegative i ht hj hp)

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.bulk_entropy_nonnegative
#print axioms Kasumi.BuriedWeak.production_nonnegative
#print axioms Kasumi.BuriedWeak.entropy_balance
#print axioms Kasumi.BuriedWeak.entropy_inequality
#print axioms Kasumi.BuriedWeak.entropy_measure
#print axioms Kasumi.BuriedWeak.interior_entropy
