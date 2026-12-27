import FanSlack
import FanTotal

/-! Rational inputs for two measured channels. Only the pressure range, sample time, grid, count, calibration, pressure shifts, noise level and solve mode are needed. -/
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

structure PairInput where
  run : BuriedFV.QInput
  sample : ℚ
  ε : ℚ
  α : ℚ
  Λ : ℚ
  method : Option ℕ
  deriving Repr

open Buried (Train)
open BuriedFV (QInput Components Within QTerms asTerms closeSum qWindow validInput asRange)
variable {a : Range} (o : PairInput) (v : ℚ × ℚ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

def settings : PressureScan.Data :=
  ⟨o.run.count,o.run.lo,o.run.hi,o.sample,o.run.steps.sum,o.ε,fun _ => 0⟩
def pairReady : Bool :=
  decide (validInput o.run=true ∧ o.run.lo<o.run.hi ∧ 0 ≤ o.sample ∧
    o.sample ≤ qWindow o.run ∧ 0 < o.ε ∧ o.α ≠ 0 ∧ 0 ≤ o.Λ)
def qLag := qWindow o.run+o.sample/2
def qPriorRange := 2*qLag o*o.run.count*(o.run.hi-o.run.lo)
def qBudget := min o.ε (qPriorRange o)
def qSlope := o.run.steps.sum/qLag o
def qRisk := qSlope o*qBudget o
def qSlack := qWindow o.run*qRisk o
def qHomogeneous (p : ℚ) :=
  let r := (p-1)^2/(p+3)
  (4*qLag o*(o.run.count*r),4*qLag o*(o.run.count*(p-1-r)))
def qPriorPair :=
  let l := qHomogeneous o o.run.lo
  let h := qHomogeneous o o.run.hi
  ((l.1+h.1)/2,(l.2+h.2)/2)
def qChoose := if o.ε ≤ qPriorRange o then v else qPriorPair o
def realPair (v : ℚ × ℚ) : Channels := (v.1,v.2)
def qPressure := o.run.count+((qChoose o v).1+(qChoose o v).2)/(4*qLag o)
def qShock := qSlope o*(qChoose o v).1

structure PairReady (o : PairInput) (a : Range) : Prop where
  model : PressureScan.On (settings o) a
  nontrivial : a.lo < a.hi
  count : 0 < o.run.count
  schedule : Schedule a 0 (grid o.run.steps)
  sample : (o.sample:ℝ) ∈ Icc 0 (window a)
  positive : 0 < (o.ε:ℝ)
  shear : (o.α:ℝ) ≠ 0
  shifts : 0 ≤ (o.Λ:ℝ)

theorem pair_ready (h : pairReady o=true) : ∃ a, PairReady o a := by
  obtain ⟨hv,hδ,hl,hu,he,hα,hΛ⟩ := of_decide_eq_true h
  have hs := BuriedFV.qSchedule o.run hv
  refine ⟨asRange o.run hv,⟨⟨rfl,rfl⟩,?_,BuriedFV.qCount o.run hv,
    ⟨le_rfl,hs.nonneg,?_⟩,⟨?_,?_⟩,?_,?_,?_⟩⟩
  · simp only [asRange];exact_mod_cast hδ
  · rw [zero_add];exact hs.finish
  · exact_mod_cast hl
  · rw [←BuriedFV.qWindow_cast o.run hv];exact_mod_cast hu
  · exact_mod_cast he
  · exact_mod_cast hα
  exact_mod_cast hΛ

variable (h : PairReady o a)
include h
theorem input_window : (qWindow o.run : ℝ)=window a :=
  PressureScan.window_exact (settings o) h.model

theorem input_lag : (qLag o : ℝ)=lag a o.sample :=
  PressureScan.lag_exact (settings o) h.model

theorem input_width : (o.run.hi:ℝ)-(o.run.lo:ℝ)=a.hi-a.lo := by
  exact congrArg₂ (·-·) h.model.2 h.model.1

theorem input_prior : (qPriorRange o : ℝ)=priorRange a o.run.count o.sample := by
  simp [qPriorRange,input_lag o h,priorRange,input_width o h]

theorem input_budget : (qBudget o : ℝ)=min (o.ε:ℝ) (priorRange a o.run.count o.sample) := by
  simp [qBudget,input_prior o h]

theorem input_slope :
    (qSlope o : ℝ)=shockSlope a o.sample (grid o.run.steps).sum := by
  rw [qSlope,Rat.cast_div,input_lag o h,grid_sum,shockSlope]

theorem input_risk :
    (qRisk o : ℝ)=risk a o.run.count o.sample (grid o.run.steps).sum o.ε := by
  rw [qRisk,Rat.cast_mul,input_slope o h,input_budget o h];rfl

theorem input_slack :
    (qSlack o : ℝ)=margin a o.sample (grid o.run.steps).sum*(qBudget o:ℝ) := by
  rw [qSlack,qRisk,Rat.cast_mul,Rat.cast_mul,input_window o h,input_slope o h,margin,mul_assoc]

end Kasumi.Fan
#print axioms Kasumi.Fan.pair_ready
#print axioms Kasumi.Fan.input_window
#print axioms Kasumi.Fan.input_lag
#print axioms Kasumi.Fan.input_width
#print axioms Kasumi.Fan.input_prior
#print axioms Kasumi.Fan.input_budget
#print axioms Kasumi.Fan.input_slope
#print axioms Kasumi.Fan.input_risk
#print axioms Kasumi.Fan.input_slack
