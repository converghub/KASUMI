import BuriedWeakAllocation

/-! A single pressure snapshot gives a balanced finite protocol. The same sharp bound holds with arbitrary on-sheet readings and bounded errors away from the sheet. Velocity and gradients of the observed data are not required. -/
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

variable (B : Rect) (i : I) (s : ℕ) (u E : ℝ)

def measureOnce (a : Range) (ξ r t : ℝ) (m : ℕ) (sensor : ℝ → ℝ) :=
  distributed P a B i (quota m s) u E (allocatedBits a ξ i (quota m s) P.D r t P.L sensor)

theorem measured_budget (m : ℕ) (r t : ℝ) (sensor : ℝ → ℝ) (M U : ℝ) :
    let v := measureOnce P B i s u E a ξ r t m sensor
    U-v.2.1 = v.1 + area B*asDrag m u + v.2.2 + (M-E) + (U-M) := by
  simp only [measureOnce,distributed,estimateGap]
  ring

theorem ideal_sensor (k : Index T) (r z : ℝ) :
    OffSheet P T ξ k r i z t (pointPressure P T ξ t z i) := by
  intro m _ _
  rw [sub_self,abs_zero]
  exact margin_pos i a

variable {u}

theorem measured_solution (hc : ContDiff ℝ 1 P.b) (ha : P.α ≠ 0)
    (hm : 0 < T.points.length) (hu : u ∈ times a) {r z : ℝ} (hr : r^2=1)
    (ht : t ∈ times a) {sensor : ℝ → ℝ} (hs : ∀ k, OffSheet P T ξ k r i z t sensor) :
    let m := T.points.length
    let v := measureOnce P B i s u E a ξ r t m sensor
    WeakSolution P T ξ ∧ Vortical P T ξ ∧ (∑ k, quota m s k) = s ∧
      loss P T ξ B u E v ≤ optimalRadius a B u m s ∧
      IsLeast (adaptiveRisk P a ξ B u E m s) (optimalRadius a B u m s) ∧
      ∀ M U, U-v.2.1 = v.1 + area B*asDrag m u + v.2.2 + (M-E) + (U-M) := by
  obtain ⟨hw,hv⟩ := vortical_solution P T ξ hc ha
  refine ⟨hw,hv,quota_spent hm s,?_,bit_budget_minimax P a ξ B E hc.continuous hu hm s,
    measured_budget P ξ B i s u E _ _ _ _⟩
  have he := allocated_sensor P a ξ B i E (quota T.points.length s) hu hc.continuous hr ht hs
  rwa [optimal_formula a B u hm s] at he

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.measured_budget
#print axioms Kasumi.BuriedWeak.ideal_sensor
#print axioms Kasumi.BuriedWeak.measured_solution
