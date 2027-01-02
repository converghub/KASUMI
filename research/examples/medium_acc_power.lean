import medium_acc_state

/-! Exact normal energy and mechanical power per unit transverse area.
The shock converts mechanical power into internal energy just once. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Driven
open Material MeasureTheory Set

variable {a b K x M : ℝ} {R V : ℝ → ℝ}

theorem layer_continuity (hl : ∀ x ∈ Icc a b, LayerAt K R V x)
    (hz : ∀ x ∈ Icc a b, (V x-2*x)^2 < K * R x) :
    ContinuousOn R (Icc a b) ∧ ContinuousOn V (Icc a b) ∧
      ContinuousOn (deriv V) (Icc a b) := by
  have hc (x) (hx : x ∈ Icc a b) : ContinuousAt R x ∧ ContinuousAt V x := by
    obtain ⟨_,_,_,hr,hv,_⟩ := hl x hx
    exact ⟨hr.continuousAt,hv.continuousAt⟩
  have hr : ContinuousOn R (Icc a b) := fun x h => (hc x h).1.continuousWithinAt
  have hv : ContinuousOn V (Icc a b) := fun x h => (hc x h).2.continuousWithinAt
  have hw : ContinuousOn (fun x => V x-2*x) (Icc a b) :=
    hv.sub (continuousOn_const.mul continuousOn_id)
  refine ⟨hr,hv,?_⟩
  refine ContinuousOn.congr (f := fun x => ((V x-2*x)*V x-2*K*R x)/(K*R x-(V x-2*x)^2))
    (((hw.mul hv).sub (continuousOn_const.mul hr)).div
    ((continuousOn_const.mul hr).sub (hw.pow 2)) (fun t ht => (sub_pos.mpr (hz t ht)).ne')) ?_
  intro t ht
  obtain ⟨_,r,v,_,hd,hm,hf⟩ := hl t ht
  rw [hd.deriv]
  apply (eq_div_iff (sub_pos.mpr (hz t ht)).ne').mpr
  linear_combination K * hm - (V t-2*t) * hf

def normalWork (K : ℝ) (R V : ℝ → ℝ) (x : ℝ) : ℝ :=
  (V x-2*x)*(R x*(V x)^2/2) + V x*(K*(R x)^2/2)

def normalEnergy (K : ℝ) (R V : ℝ → ℝ) (x : ℝ) : ℝ :=
  normalWork K R V x + (V x-2*x)*(K*(R x)^2/2)

theorem integrated_rates (h : LayerAt K R V x) :
    HasDerivAt (normalWork K R V)
      (-6*(R x*(V x)^2/2) - (-(K*(R x)^2/2) * deriv V x)) x ∧
    HasDerivAt (normalEnergy K R V)
      (-6*(R x*(V x)^2/2 + K*(R x)^2/2)) x := by
  obtain ⟨_,r,v,hr,hv,hm,hf⟩ := h
  have hw := hv.sub ((hasDerivAt_id' x).const_mul 2)
  have hp := ((hr.pow 2).const_mul K).div_const 2
  have hk := (hr.mul (hv.pow 2)).div_const 2
  have hn := (hw.mul hk).add (hv.mul hp)
  rw [hv.deriv]
  refine ⟨hn.congr_deriv ?_,(hn.add (hw.mul hp)).congr_deriv ?_⟩
  · dsimp
    linear_combination (V x)^2/2 * hm + R x * V x * hf
  · dsimp
    linear_combination ((V x)^2/2+K*R x) * hm + R x * V x * hf

theorem incident_rates (hM : 1 < M) (hr : R a = ratio M) (ha : V a = slip M + 2*a) :
    normalEnergy (tailK M) R V a = M*(1/2+(M+2*a)^2/2)+(M+2*a)/2 ∧
    normalWork (tailK M) R V a +
      Sweep.reversible (incident M) + Reaction.heat (incident M) =
        M*(M+2*a)^2/2 + (M+2*a)/2 := by
  obtain ⟨hi,hm,_⟩ := prescribed hM
  have hm' := one_pos.trans hM
  have hr' := one_pos.trans (ratio_gt hM)
  have hp : tailK M * (ratio M)^2/2 = tailP M := by unfold tailK; field_simp
  have hq : Reaction.push (incident M) = M*incident M := by
    rw [Reaction.push,max_eq_left hi.le,hm]
  rw [add_assoc (normalWork _ _ _ _),Sweep.compression_internal hi.le,hq]
  unfold normalEnergy normalWork
  rw [hr,ha,hp]
  unfold slip ratio tailP incident
  constructor <;> field_simp <;> ring

structure GasBudget (M a b : ℝ) (R V : ℝ → ℝ) : Prop where
  total : 6*(∫ x in a..b, R x*(V x)^2/2 + tailK M*(R x)^2/2) +
    2*b*(tailK M*(R b)^2/2) = M*(1/2+(M+2*a)^2/2)+(M+2*a)/2
  split : 6*(∫ x in a..b, R x*(V x)^2/2) +
    (∫ x in a..b, -(tailK M*(R x)^2/2) * deriv V x) +
    Sweep.reversible (incident M) + Reaction.heat (incident M) +
    2*b*(tailK M*(R b)^2/2) = M*(M+2*a)^2/2 + (M+2*a)/2
  compression : ∀ x ∈ Icc a b, 0 ≤ -(tailK M*(R x)^2/2) * deriv V x
  work_nonneg : 0 ≤ ∫ x in a..b, -(tailK M*(R x)^2/2) * deriv V x

theorem gas_budget (hM : 1 < M) (hab : a < b)
    (hl : ∀ x ∈ Icc a b, LayerAt (tailK M) R V x)
    (hz : ∀ x ∈ Icc a b, (V x-2*x)^2 < tailK M * R x)
    (hv : ∀ x ∈ Icc a b, deriv V x ≤ 0) (hr : R a = ratio M)
    (ha : V a = slip M + 2*a) (hb : V b = 2*b) : GasBudget M a b R V := by
  obtain ⟨cr,cv,cd⟩ := layer_continuity hl hz
  have hp : ContinuousOn (fun x => tailK M*(R x)^2/2) (Icc a b) := by fun_prop
  have hk : ContinuousOn (fun x => R x*(V x)^2/2) (Icc a b) := by fun_prop
  have hj : ContinuousOn (fun x => -(tailK M*(R x)^2/2) * deriv V x) (Icc a b) :=
    hp.neg.mul cd
  have hw (x) (hx : x ∈ Icc a b) : 0 ≤ -(tailK M*(R x)^2/2) * deriv V x := by
    have := tailK_pos hM
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) (hv x hx)
  have hs (x) (hx : x ∈ uIcc a b) : LayerAt (tailK M) R V x :=
    hl x (by rwa [uIcc_of_le hab.le] at hx)
  obtain ⟨he,hf⟩ := incident_rates hM hr ha
  refine ⟨?_,?_,hw,intervalIntegral.integral_nonneg hab.le hw⟩
  · have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => (integrated_rates (hs x hx)).2)
      ((continuousOn_const.mul (hk.add hp)).intervalIntegrable_of_Icc hab.le)
    have hwall : normalEnergy (tailK M) R V b = 2*b*(tailK M*(R b)^2/2) := by
      simp [normalEnergy,normalWork,hb]
    rw [intervalIntegral.integral_const_mul,hwall,he] at h
    linarith
  · have hi : IntervalIntegrable (fun x => -6*(R x*(V x)^2/2)) volume a b :=
      (continuousOn_const.mul hk).intervalIntegrable_of_Icc hab.le
    have hj' := hj.intervalIntegrable_of_Icc (μ := volume) hab.le
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => (integrated_rates (hs x hx)).1) (hi.sub hj')
    have hwall : normalWork (tailK M) R V b = 2*b*(tailK M*(R b)^2/2) := by
      simp [normalWork,hb]
    rw [intervalIntegral.integral_sub hi hj',intervalIntegral.integral_const_mul,hwall] at h
    linarith

end Kasumi.FreeBoundary.Medium.Driven
end
#print axioms Kasumi.FreeBoundary.Medium.Driven.layer_continuity
#print axioms Kasumi.FreeBoundary.Medium.Driven.integrated_rates
#print axioms Kasumi.FreeBoundary.Medium.Driven.incident_rates
#print axioms Kasumi.FreeBoundary.Medium.Driven.gas_budget
