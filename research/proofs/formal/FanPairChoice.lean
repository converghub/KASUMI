import FanPairInput

/-! Comparison with the prior is decided over the rationals before the logarithm is approximated. -/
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
open BuriedFV (QInput Components Within QTerms asTerms closeSum qWindow validInput asRange)
variable {a : Range} (o : PairInput) (v : ℚ × ℚ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

variable (D B z : ℝ) (h : PairReady o a)

include h
theorem input_homogeneous (p : ℚ) :
    realPair (qHomogeneous o p)=homogeneous a o.run.count o.sample p := by
  simp [qHomogeneous,realPair,input_lag o h,homogeneous,partner,rate]

theorem input_prior_pair : realPair (qPriorPair o)=priorPair a o.run.count o.sample := by
  have he : realPair (qPriorPair o)=midPair (realPair (qHomogeneous o o.run.lo))
      (realPair (qHomogeneous o o.run.hi)) := by
    simp [realPair,qPriorPair,midPair]
  have hl : (o.run.lo:ℝ)=a.lo := h.model.1
  have hh : (o.run.hi:ℝ)=a.hi := h.model.2
  rw [he,input_homogeneous o h,input_homogeneous o h,hl,hh,priorPair]

theorem input_choice :
    realPair (qChoose o v)=if (o.ε:ℝ) ≤ priorRange a o.run.count o.sample then realPair v
      else priorPair a o.run.count o.sample := by
  simp only [←input_prior o h,Rat.cast_le,qChoose]
  split <;> simp [input_prior_pair o h]

theorem input_pressure :
    (qPressure o v:ℝ)=fromPair a o.run.count o.sample (realPair (qChoose o v)) := by
  simp [qPressure,fromPair,realPair,input_lag o h]

theorem input_shock :
    (qShock o v:ℝ)=shockSlope a o.sample (grid o.run.steps).sum*(realPair (qChoose o v)).1 := by
  simp [qShock,realPair,input_slope o h]

theorem budget_positive : 0 < (qBudget o:ℝ) := by
  rw [input_budget o h]
  have h₁ := h.count
  have h₂ := Buried.lag_pos a h.sample.1
  have h₃ := sub_pos.mpr h.nontrivial
  exact lt_min h.positive (by unfold priorRange;positivity)

theorem slack_positive (ht : 0 < (grid o.run.steps).sum) : 0 < qSlack o := by
  have hv : 0 < (qSlack o:ℝ) := by
    rw [input_slack o h]
    exact mul_pos (mul_pos (window_pos a) (div_pos ht (Buried.lag_pos a h.sample.1)))
      (budget_positive o h)
  exact_mod_cast hv

theorem chosen_close {U : Train a} (hU : U.points.length=o.run.count)
    (hv : gap₁ (realPair v) (signals D B z o.α U o.sample) ≤ o.ε) :
    gap₁ (signals D B z o.α U o.sample) (realPair (qChoose o v)) ≤ (qBudget o:ℝ) := by
  rw [gap_symm,input_choice o v h,input_budget o h]
  split
  · rename_i he
    rwa [min_eq_left he]
  rename_i he
  rw [min_eq_right (le_of_not_ge he),signals_exact h.sample D B z _ h.shear U,←hU]
  exact box_distance U h.sample.1

end Kasumi.Fan
#print axioms Kasumi.Fan.input_homogeneous
#print axioms Kasumi.Fan.input_prior_pair
#print axioms Kasumi.Fan.input_choice
#print axioms Kasumi.Fan.input_pressure
#print axioms Kasumi.Fan.input_shock
#print axioms Kasumi.Fan.budget_positive
#print axioms Kasumi.Fan.slack_positive
#print axioms Kasumi.Fan.chosen_close
