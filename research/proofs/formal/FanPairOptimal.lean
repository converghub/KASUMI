import FanPairWitness

/-! For strictly positive aggregate noise and a nondegenerate prior the rational solution attains the exact joint minimax radius, including the logarithmic work and drag terms. The guarantee is conditional on the measurement bound. -/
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

variable (hΛ : (o.Λ:ℝ)=∑ i,L i)

include h hΛ
theorem rational_upper :
    rationalRisk L hL D B z o a (qRisk o) (fun y => asTerms (qSpinTerms o y)) := by
  intro U hU y hy
  dsimp only
  have hc := chosen_close o y D B z h hU hy
  have hd : |changeDrag o a y| ≤ margin a o.sample (grid o.run.steps).sum*(qBudget o:ℝ) := by
    rw [←input_slack o h,changeDrag,abs_sub_comm];exact drag_within o y h
  rw [←sensor_recovers D B z o.α L hL U (constantPolicy o.method) h.schedule h.sample h.shear,
    hU,amended_cast o y L h hΛ,qRisk,Rat.cast_mul,input_slope o h]
  exact amended_bound _ _ _ _ h.sample.1 (end_time h.schedule) hc hd

theorem rational_minimax (K : ℝ) :
    (∃ E, rationalRisk L hL D B z o a K E) ↔ (qRisk o:ℝ) ≤ K := by
  refine ⟨fun ⟨_,hr⟩ => rational_lower o L hL D B z h hr,fun hK => ?_⟩
  exact ⟨_,fun U hU y hy => looser (rational_upper o L hL D B z h hΛ U hU y hy) hK⟩

omit h in
theorem spin_all {r : SpinReport} (hr : diagnoseSpin o v=some r) :
    ∃ a, PairReady o a ∧
      ((r.radius:ℝ)=min (shockSlope a o.sample (grid o.run.steps).sum*o.ε)
        (2*(grid o.run.steps).sum*o.run.count*(a.hi-a.lo))) ∧
      (∀ U : Train a, U.points.length=o.run.count →
        Calculation D B z o.α L hL U (constantPolicy o.method) (grid o.run.steps) ∧
        (r.computed:ℝ)=computed D B z o.α L hL U (constantPolicy o.method) (grid o.run.steps) ∧
        (gap₁ (realPair v) (signals D B z o.α U o.sample) ≤ o.ε →
          Within r.radius (actual D B z o.α L hL U (constantPolicy o.method) (grid o.run.steps))
            (asTerms r.estimates))) ∧
      (∀ K : ℝ, (∃ E, rationalRisk L hL D B z o a K E) ↔ (r.radius:ℝ) ≤ K) := by
  rw [diagnoseSpin] at hr
  split at hr
  · rename_i hy
    obtain ⟨a,h⟩ := pair_ready o hy
    cases hr
    refine ⟨a,h,(input_risk o h).trans (radius_value _ _ h.sample.1
      (end_time h.schedule).1 _),?_,rational_minimax o L hL D B z h hΛ⟩
    intro U hU
    refine ⟨calculation _ _ _ _ _ _ _ _ h.schedule (hU.symm ▸ h.count),
      total_cast o L hL D B z h hΛ U hU,?_⟩
    exact rational_upper o L hL D B z h hΛ U hU v
  contradiction

omit h hΛ in
theorem spin_input : (diagnoseSpin o v).isSome=pairReady o := by
  rw [diagnoseSpin]
  split <;> simp_all

end Kasumi.Fan
#print axioms Kasumi.Fan.rational_upper
#print axioms Kasumi.Fan.rational_minimax
#print axioms Kasumi.Fan.spin_all
#print axioms Kasumi.Fan.spin_input
