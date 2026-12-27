import PressureScanSolver
import BuriedFVComplete

/-! All six outputs include the reversible work. Once the first power is known, the exact joint max-norm risk equals the scalar shock risk. -/
namespace Kasumi.PressureScan
open Cut Finset
open Buried Buried.Hermite
open BuriedFV
open SlipShock (I)
variable {a : Range} {N : ℕ} {s ε : ℝ} {R : ℕ → ℝ} {H : List ℝ} {A : Train a}
variable (D : ℝ) (b : ℝ → ℝ) (y α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
    (hn : 2 ≤ N) (hs : 0 ≤ s) (w : Schedule a H)

theorem ideal_error (X G E : ℝ) (K : ℝ) :
    Within K (assemble a N H X G (changeExact a H.sum))
      (assemble a N H E G (changeExact a H.sum)) ↔ |X-E| ≤ K := by
  constructor
  · exact fun h => h.shock
  intro h
  have hk := (abs_nonneg _).trans h
  constructor
  · simp only [assemble,sub_sub_sub_cancel_right,sub_sub_sub_cancel_left,abs_sub_comm E X]
    exact h
  · exact h
  all_goals simp [assemble,hk]

include hn hs
theorem gross_value (ha : FitsScan D b y α A N s ε R) :
    gross A H.sum = caloric a N s H.sum R := by
  have hv := (scan_iff D b y α hs).mp ha.2.1
  rw [gross_form,caloric,hv 1 (by omega),test_add,test_constant,ha.1]
  simp only [powers,pow_one,show HMul.hMul (1:ℝ)=(fun x : ℝ => x) by funext x; exact one_mul x]
  ring

include w
theorem joint_value (ha : FitsScan D b y α A N s ε R) (K E : ℝ) :
    Within K (exactTerms D α L hL b y A H)
      (assemble a N H E (caloric a N s H.sum R) (changeExact a H.sum)) ↔
      |readShock D b y α L hL A H.sum-E| ≤ K := by
  rw [exact_direct D α L hL b y A w,ha.1,gross_value D b y α hn hs ha,ideal_error]

theorem conditional_joint {l u : ℝ} (h₀ : R 0=4*N) (h : Limits a N s ε R l u) (K : ℝ) :
    (∃ O, ∀ A : Train a, FitsScan D b y α A N s ε R → Within K (exactTerms D α L hL b y A H) O) ↔
      (Hermite.heat a N s H.sum R l-Hermite.heat a N s H.sum R u)/2 ≤ K := by
  have hc := fun x => conditional D b y α hs h₀ L hL (allowed_time w) hn h x K
  constructor
  · rintro ⟨O,hO⟩
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans ((hc O.shock).mp fun _ ha => (hO _ ha).shock)
  intro hk
  let z := (Hermite.heat a N s H.sum R l+Hermite.heat a N s H.sum R u)/2
  have hh := (hc z).mpr (by simpa only [z,sub_self,abs_zero,add_zero])
  exact ⟨_,fun _ ha => (joint_value D b y α L hL hn hs w ha K z).mpr (hh _ ha)⟩

end Kasumi.PressureScan
#print axioms Kasumi.PressureScan.ideal_error
#print axioms Kasumi.PressureScan.gross_value
#print axioms Kasumi.PressureScan.joint_value
#print axioms Kasumi.PressureScan.conditional_joint
