import BuriedWeakMachRange

/-! All fifteen conservation equations with independently chosen four-variable test functions. Production and fluxes refer to one and the same Eulerian field. -/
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

abbrev Five := Option (Option V)
abbrev TestSystem := I → Five → Test4

def lawOf : Five → Kind
  | none => .mass
  | some none => .energy
  | some (some k) => .momentum k

theorem conserved_slot (j : Five) : conservative (lawOf j) := by
  cases j with
  | none => trivial
  | some v => cases v <;> trivial

def system (ψ : TestSystem) (t₀ t₁ : ℝ) :=
  ∑ i, ∑ j, tested P T ξ i (lawOf j) (ψ i j) B t₀ t₁

def systemStock (ψ : TestSystem) (t : ℝ) :=
  ∑ i, ∑ j, stock P T ξ i (lawOf j) (ψ i j) B t

def systemBoundary (ψ : TestSystem) (t₀ t₁ : ℝ) :=
  ∑ i, ∑ j, (throughEnds P i (lawOf j) (ψ i j) B T ξ t₀ t₁ +
    sides P T ξ i (lawOf j) (ψ i j) B t₀ t₁)

variable (ψ : TestSystem)

variable {P} {t₀ t₁ : ℝ} (hc : Continuous P.b) (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)
include hc ht hj

theorem system_balance :
    system P T ξ B ψ t₀ t₁ + systemStock P T ξ B ψ t₀ =
      systemStock P T ξ B ψ t₁ + systemBoundary P T ξ B ψ t₀ t₁ := by
  unfold system systemStock systemBoundary
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [weak_conservation T ξ i _ _ B hc ht hj (conserved_slot j),add_assoc]

theorem system_interior
    (hz : ∀ i j, ZeroTrace P T ξ (ψ i j) B t₀ t₁) :
    system P T ξ B ψ t₀ t₁ = 0 :=
  Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    weak_euler i (lawOf j) ht (hz i j) hc hj (conserved_slot j)

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.conserved_slot
#print axioms Kasumi.BuriedWeak.system_balance
#print axioms Kasumi.BuriedWeak.system_interior
