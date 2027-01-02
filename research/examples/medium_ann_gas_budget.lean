import medium_ann_gas_budget_rates

/-! Normal power and internal energy of the gas between shock and contact. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Material MeasureTheory Set
open Driven (front ratio slip tailK tailK_pos normalWork normalEnergy incident_rates)

structure GasBudget (M b : ℝ) (R V : ℝ → ℝ) : Prop where
  total : 8*(∫ x in (front M)..b, x*(R x*(V x)^2/2 + tailK M*(R x)^2/2)) +
    2*b^2*(tailK M*(R b)^2/2) =
    front M*(M*(1/2+(M+2*front M)^2/2)+(M+2*front M)/2)
  split : 8*(∫ x in (front M)..b, x*(R x*(V x)^2/2)) +
    (∫ x in (front M)..b, -(tailK M*(R x)^2/2)*(x*deriv V x+V x)) +
    front M * Sweep.reversible (incident M) + front M * Reaction.heat (incident M) +
    2*b^2*(tailK M*(R b)^2/2) = front M*(M*(M+2*front M)^2/2+(M+2*front M)/2)
  compression : ∀ x ∈ Icc (front M) b,
    0 ≤ -(tailK M*(R x)^2/2)*(x*deriv V x+V x)
  work_nonneg : 0 ≤ ∫ x in (front M)..b, -(tailK M*(R x)^2/2)*(x*deriv V x+V x)

theorem gas_budget {M b : ℝ} {R V : ℝ → ℝ} (hM : 1 < M) (hab : front M < b)
    (hl : ∀ x ∈ Icc (front M) b, Layer (tailK M) R V x)
    (hz : ∀ x ∈ Icc (front M) b, (V x-2*x)^2 < tailK M * R x)
    (hv : ∀ x ∈ Icc (front M) b, x*deriv V x+V x ≤ 0)
    (hr : R (front M) = ratio M) (ha : V (front M) = slip M + 2*front M)
    (hb : V b = 2*b) : GasBudget M b R V := by
  obtain ⟨cr,cv,cd⟩ := layer_continuity hl hz
  have hp : ContinuousOn (fun x => tailK M*(R x)^2/2) (Icc (front M) b) := by fun_prop
  have hk : ContinuousOn (fun x => R x*(V x)^2/2) (Icc (front M) b) := by fun_prop
  have hj : ContinuousOn (fun x => -(tailK M*(R x)^2/2)*(x*deriv V x+V x))
      (Icc (front M) b) := hp.neg.mul ((continuousOn_id.mul cd).add cv)
  have hw (x) (hx : x ∈ Icc (front M) b) :
      0 ≤ -(tailK M*(R x)^2/2)*(x*deriv V x+V x) := by
    have := tailK_pos hM
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) (hv x hx)
  have hs (x) (hx : x ∈ uIcc (front M) b) : Layer (tailK M) R V x :=
    hl x (by rwa [uIcc_of_le hab.le] at hx)
  obtain ⟨he,hf⟩ := incident_rates hM hr ha
  refine ⟨?_,?_,hw,intervalIntegral.integral_nonneg hab.le hw⟩
  · have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => (integrated_rates (hs x hx)).2)
      ((continuousOn_const.mul (continuousOn_id.mul (hk.add hp))).intervalIntegrable_of_Icc hab.le)
    have hwall : normalEnergy (tailK M) R V b = 2*b*(tailK M*(R b)^2/2) := by
      simp [normalEnergy,normalWork,hb]
    rw [intervalIntegral.integral_const_mul,hwall,he] at h
    linear_combination -h
  · have hi : IntervalIntegrable (fun x => -8*(x*(R x*(V x)^2/2))) volume (front M) b :=
      (continuousOn_const.mul (continuousOn_id.mul hk)).intervalIntegrable_of_Icc hab.le
    have hj' := hj.intervalIntegrable_of_Icc (μ := volume) hab.le
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => (integrated_rates (hs x hx)).1) (hi.sub hj')
    have hwall : normalWork (tailK M) R V b = 2*b*(tailK M*(R b)^2/2) := by
      simp [normalWork,hb]
    rw [intervalIntegral.integral_sub hi hj',intervalIntegral.integral_const_mul,hwall] at h
    linear_combination -h + front M * hf

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.gas_budget
