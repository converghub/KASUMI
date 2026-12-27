import FanPairReport

/-! The sharp lower witness has rational pressure levels and rational observed coordinates. Allowing an arbitrary real-valued decoder on rational data does not reduce the worst-case error. -/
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

open BuriedFV (copies lower_admits)

def witnessPressure := o.run.lo+qBudget o/(2*qLag o*o.run.count)
def witnessPoint :=
  let l := qHomogeneous o o.run.lo
  let w := qHomogeneous o (witnessPressure o)
  ((l.1+w.1)/2,(l.2+w.2)/2)

def rationalRisk (o : PairInput) (a : Range) (K : ℝ) (E : ℚ × ℚ → Components) :=
  ∀ U : Train a, U.points.length=o.run.count → ∀ v : ℚ × ℚ,
    gap₁ (realPair v) (signals D B z o.α U o.sample) ≤ o.ε →
    Within K (actual D B z o.α L hL U (constantPolicy o.method) (grid o.run.steps)) (E v)

include h
theorem witness_point : realPair (witnessPoint o)=
    midPair (homogeneous a o.run.count o.sample a.lo)
      (homogeneous a o.run.count o.sample (witnessPressure o)) := by
  have hv : realPair (witnessPoint o)=midPair (realPair (qHomogeneous o o.run.lo))
      (realPair (qHomogeneous o (witnessPressure o))) := by
    simp [realPair,witnessPoint,midPair]
  have hl : (o.run.lo:ℝ)=a.lo := h.model.1
  rw [hv,input_homogeneous o h,input_homogeneous o h,hl]

theorem witness_ok :
    Admits a (witnessPressure o) ∧
    2*lag a o.sample*o.run.count*((witnessPressure o:ℝ)-a.lo)=qBudget o := by
  let c := 2*lag a o.sample*o.run.count
  have hc : 0 < c := by
    have := h.count
    have := Buried.lag_pos a h.sample.1
    unfold c
    positivity
  have he : (witnessPressure o:ℝ)-a.lo=(qBudget o:ℝ)/c := by
    have hl : (o.run.lo:ℝ)=a.lo := h.model.1
    simp [witnessPressure,hl,input_lag o h,c]
  have hd : (qBudget o:ℝ)/c ≤ a.hi-a.lo := by
    apply (div_le_iff₀ hc).mpr
    rw [input_budget o h,mul_comm]
    exact min_le_right _ _
  refine ⟨⟨?_,by linarith only [hd,he]⟩,?_⟩
  · linarith only [he,div_pos (budget_positive o h) hc]
  rw [he]
  exact mul_div_cancel₀ _ hc.ne'

theorem rational_lower {K : ℝ} {E : ℚ × ℚ → Components}
    (hr : rationalRisk L hL D B z o a K E) :
    (qRisk o:ℝ) ≤ K := by
  obtain ⟨hp,hd⟩ := witness_ok o h
  have hl := lower_admits a
  have hu : (qBudget o:ℝ) ≤ o.ε := by rw [input_budget o h];exact min_le_left _ _
  have hg : gap₁ (homogeneous a o.run.count o.sample a.lo)
      (homogeneous a o.run.count o.sample (witnessPressure o))/2=(qBudget o:ℝ) := by
    rw [pair_gap o.run.count hl hp hp.1 h.sample.1]
    linear_combination hd
  have hh := hr _ (copies o.run.count hl) (witnessPoint o) (by
    rw [copies_read D B z _ h.sample h.shear _ hl,witness_point o h,
      (midpoint_distance _ _).1,hg];exact hu)
  have hi := hr _ (copies o.run.count hp) (witnessPoint o) (by
    rw [copies_read D B z _ h.sample h.shear _ hp,witness_point o h,
      (midpoint_distance _ _).2,hg];exact hu)
  have h₁ := (abs_le.mp hh.space).2
  have h₂ := (abs_le.mp hi.space).1
  simp only [actual,repeat_space D B z o.α L hL o.run.count (end_time h.schedule).1] at h₁ h₂
  have hv : (qRisk o:ℝ)=2*(grid o.run.steps).sum*o.run.count*((witnessPressure o:ℝ)-a.lo) := by
    rw [qRisk,Rat.cast_mul,input_slope o h,←hd,shockSlope]
    have ht := Buried.lag_pos a h.sample.1
    field_simp
    ring
  linarith only [hv,h₁,h₂]

end Kasumi.Fan
#print axioms Kasumi.Fan.witness_point
#print axioms Kasumi.Fan.witness_ok
#print axioms Kasumi.Fan.rational_lower
