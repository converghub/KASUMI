import BuriedWeakTotals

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

variable (P : Setup) (i : I) (t : ℝ) {n : ℕ}

def totalError (H W : ℝ) (p : Fin n → ℝ) := |H-trueHeat t p| + |W-trueWork t p|
def combined (p : Fin n → ℝ) := trueHeat t p + trueWork t p

theorem risk_dominates (H W : ℝ) (p : Fin n → ℝ) :
    |H+W-combined t p| ≤ totalError t H W p := by
  unfold combined totalError
  rw [add_sub_add_comm]
  exact abs_add_le _ _

theorem scale_bound (ht : 0 ≤ t) (H W p : Fin n → ℝ) :
    totalError t (asHeat i t H) (asWork P i t W) p ≤ multiplier i t * modelError P i H W p := by
  have hm := multiplier_nonneg i t ht
  have he (k : Fin n) :
      W k-j i+P.L i-(reversible P.L i (p k)-j i+P.L i) = W k-reversible P.L i (p k) := by
    ring
  simp only [totalError,←scale_heat i t,←scale_work P i t,asHeat,asWork,
    ←mul_sub,abs_mul,abs_of_nonneg hm,←mul_add,←Finset.sum_sub_distrib,he,
    modelError,jointError]
  rw [Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add (Finset.abs_sum_le_sum_abs _ _)
    (Finset.abs_sum_le_sum_abs _ _)) hm

theorem combined_gap (p q : Fin n → ℝ) :
    combined t q - combined t p =
      multiplier i t * ∑ k, (output P.L i (q k) - output P.L i (p k)) := by
  have hj := SlipShock.j_pos i
  simp only [combined,trueHeat,trueWork,←mul_add,←mul_sub,←Finset.sum_add_distrib,
    ←Finset.sum_sub_distrib]
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold multiplier output
  field_simp
  ring

theorem two_extremes (H W : ℝ) (p q : Fin n → ℝ) :
    combined t q - combined t p ≤ totalError t H W p + totalError t H W q := by
  have hp := (le_abs_self _).trans (risk_dominates t H W p)
  have hq := (neg_le_abs _).trans (risk_dominates t H W q)
  linarith

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.risk_dominates
#print axioms Kasumi.BuriedWeak.scale_bound
#print axioms Kasumi.BuriedWeak.combined_gap
#print axioms Kasumi.BuriedWeak.two_extremes
