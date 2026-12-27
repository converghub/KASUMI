import FanCalculation
import FanExcess

/-! A successful executable diagnosis supplies all six estimates, exact total closure and radii for every physically compatible train. Its simultaneous radius is within the requested excess of the optimal conditional value. -/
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

open Buried (Train)
open BuriedFV (Components Within QTerms asTerms qSteps)
open PressureScan (Data On T readQ course Accepted realRow)
variable {a : Range} (o : Data) (steps : List ℚ) (η : ℚ)
variable (α Λ : ℚ) (m : Option ℕ)

open PressureScan (certify rad)
open Cut (mid)
variable (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (hΛ : (Λ:ℝ)=∑ i,L i)
variable (h : Accepted o steps (η/2) a)

variable (D B z : ℝ)
variable {S : Train a} (hf : compatible D B z o α S)

theorem report_all {r : Certificate} (hr : diagnose o steps η α Λ m=some (some r))
    (hΛ : (Λ:ℝ)=∑ i,L i) :
    ∃ a : Range, On o a ∧
      (∃ S : Train a, compatible D B z o α S) ∧
      (∀ U : Train a, compatible D B z o α U →
        Calculation D B z α L hL U (constantPolicy m) (grid steps) ∧
        (r.computed:ℝ)=computed D B z α L hL U (constantPolicy m) (grid steps) ∧
        Encloses r (actual D B z α L hL U (constantPolicy m) (grid steps)) ∧
        Within r.simultaneous (actual D B z α L hL U (constantPolicy m) (grid steps))
          (asTerms r.estimates)) ∧
      (∀ K E, (∀ U : Train a, compatible D B z o α U →
        Within K (actual D B z α L hL U (constantPolicy m) (grid steps)) E) →
        (r.simultaneous:ℝ)<K+η) := by
  obtain ⟨rfl,_,a,h,S,hS⟩ := diagnose_sound o steps η α Λ m D B z hr
  refine ⟨a,h.model,⟨S,hS⟩,?_,sharp_excess o steps η α Λ m L hL h D B z hS⟩
  intro U hU
  have hv : U.points.length=o.n := hU.1
  have hn : 0<U.points.length := by have := h.length;omega
  have he := bound o steps η α Λ m L hL hΛ h D B z hU
  exact ⟨calculation D B z α L hL U (constantPolicy m) (accepted_grid o steps η h) hn,
    qComputed_cast o steps η α Λ m L hL hΛ h D B z U hv,he,enclose_uniform he rfl⟩

theorem decision {r : Option Certificate} (hr : diagnose o steps η α Λ m=some r) :
    ∃ a, Accepted o steps (η/2) a ∧
      (r.isSome=true ↔ ∃ U : Train a, compatible D B z o α U) := by
  cases r with
  | none =>
    obtain ⟨a,h,hno⟩ := diagnose_reject o steps η α Λ m D B z hr
    exact ⟨a,h,iff_of_false (by decide) hno⟩
  | some r =>
    obtain ⟨_,_,a,h,hyes⟩ := diagnose_sound o steps η α Λ m D B z hr
    exact ⟨a,h,iff_of_true rfl hyes⟩

theorem diagnosis_iff :
    (diagnose o steps η α Λ m).isSome=true ↔
      0 ≤ Λ ∧ PressureScan.ready o steps (η/2)=true := by
  by_cases hv : Λ < 0
  · simp [diagnose,hv,not_le.mpr hv]
  rw [diagnose,if_neg hv,PressureScan.assess,PressureScan.run]
  split <;> simp_all [le_of_not_gt hv]

end Kasumi.Fan
#print axioms Kasumi.Fan.report_all
#print axioms Kasumi.Fan.decision
#print axioms Kasumi.Fan.diagnosis_iff
