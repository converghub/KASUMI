import material_cell

/-! Exact saturation of the observation bound by a velocity fluctuation.
The fields are kinematic witnesses, with no evolution law imposed. -/
noncomputable section
namespace Kasumi.FreeBoundary.Material
open Coupled hiding elastic
open MeasureTheory

def signCell (μ : Measure Vec) (F : Mat) (j k p D : ℝ) (χ : Vec → ℝ) : Cell where
  μ := μ
  ρ := 2
  k := k
  p := p
  F := F
  j := j
  v := 0
  G := fun _ => F
  r := fun _ => j
  w := fun x => ![0, Real.sqrt D * χ x, 0]

variable {μ : Measure Vec} [IsProbabilityMeasure μ] {F : Mat} {j k p D : ℝ}
  {χ : Vec → ℝ}

omit [IsProbabilityMeasure μ] in
theorem sign_domain (hj : 0 < j) (hJ : j^3 = jac F) (hk : 0 ≤ k) (hp : 0 ≤ p)
    (hχ : CellMoment μ χ 0) (D : ℝ) : CellDomain (signCell μ F j k p D χ) := by
  refine ⟨by norm_num [signCell], hk, hp, hj, hJ,
    Filter.Eventually.of_forall (fun _ => ⟨hj,hJ⟩), ?_,
    fun _ _ => aemeasurable_const, aemeasurable_const⟩
  intro i
  fin_cases i
  · exact aemeasurable_const
  · exact aemeasurable_const.mul hχ.1.aemeasurable
  · exact aemeasurable_const

theorem sign_velocity (hχ : CellMoment μ χ 0) (F : Mat) (j k p D : ℝ) (i : Axis) :
    CellMoment μ (fun x => (signCell μ F j k p D χ).w x i) 0 := by
  fin_cases i
  · simpa only [mul_zero] using cell_moment_const (μ := μ) 0
  · simpa only [mul_zero] using cell_moment_scale (Real.sqrt D) hχ
  · simpa only [mul_zero] using cell_moment_const (μ := μ) 0

theorem sign_constant (a : ℝ) : CellMoment μ (fun _ => a) a := by
  simpa [Measure.real] using cell_moment_const (μ := μ) a

theorem sign_observation (F : Mat) (j k p D : ℝ) (χ : Vec → ℝ) :
    cellObservation (signCell μ F j k p D χ) 0 F (j^3) = quartic k p F j := by
  simp [cellObservation,signCell,Measure.real,cellBase,rowPair,quarticLinear,contract]

omit [IsProbabilityMeasure μ] in
theorem sign_fluctuation (hD : 0 ≤ D) (hχ : ∀ᵐ x ∂μ, |χ x| = 1)
    (F : Mat) (j k p : ℝ) :
    let c := signCell μ F j k p D χ
    ∀ᵐ x ∂μ, cellEnergy c x = quartic k p F j + D ∧ cellError c x = D := by
  filter_upwards [hχ] with x hx
  have hv : (Real.sqrt D * χ x) * (Real.sqrt D * χ x) = D := by
    rw [← pow_two,mul_pow,Real.sq_sqrt hD,← sq_abs (χ x),hx]
    ring
  simp [cellEnergy,cellError,signCell,rowPair,contract,Fin.sum_univ_three,hv,add_comm]

theorem sign_integrals (hD : 0 ≤ D) (hχ : ∀ᵐ x ∂μ, |χ x| = 1)
    (F : Mat) (j k p : ℝ) :
    let c := signCell μ F j k p D χ
    CellMoment μ (cellEnergy c) (quartic k p F j + D) ∧ CellMoment μ (cellError c) D := by
  have h := sign_fluctuation hD hχ F j k p
  have he := h.mono fun _ hx => hx.1.symm
  have hr := h.mono fun _ hx => hx.2.symm
  exact ⟨⟨(integrable_const _).congr he,(integral_congr_ae he).symm.trans (sign_constant _).2⟩,
    ⟨(integrable_const _).congr hr,(integral_congr_ae hr).symm.trans (sign_constant _).2⟩⟩

theorem cell_attainment (hj : 0 < j) (hJ : j^3 = jac F) (hk : 0 ≤ k) (hp : 0 ≤ p)
    (hD : 0 ≤ D) (hm : CellMoment μ χ 0) (hχ : ∀ᵐ x ∂μ, |χ x| = 1) :
    let c := signCell μ F j k p D χ
    CellDomain c ∧
    CellMoment μ (cellEnergy c) (quartic k p F j + D) ∧
    (∀ i, CellMoment μ (fun x => c.w x i) 0) ∧
    (∀ i l, CellMoment μ (fun x => c.G x i l) (F i l)) ∧
    CellMoment μ (fun x => (c.r x)^3) (j^3) ∧
    cellObservation c 0 F (j^3) = quartic k p F j ∧
    CellMoment μ (cellError c) D := by
  obtain ⟨he,hr⟩ := sign_integrals hD hχ F j k p
  exact ⟨sign_domain hj hJ hk hp hm D, he, sign_velocity hm F j k p D,
    fun i l => sign_constant (μ := μ) (F i l), sign_constant (μ := μ) (j^3),
    sign_observation (μ := μ) F j k p D χ, hr⟩

def halfSign (s : Set Vec) (x : Vec) := s.indicator (fun _ => (2 : ℝ)) x - 1

theorem half_sign {s : Set Vec} (hs : MeasurableSet s) (hm : μ.real s = 1/2) :
    CellMoment μ (halfSign s) 0 ∧ ∀ᵐ x ∂μ, |halfSign s x| = 1 := by
  have hi := (integrable_const (μ := μ) (2 : ℝ)).indicator hs
  have ho := integrable_const (μ := μ) (1 : ℝ)
  refine ⟨⟨hi.sub ho, ?_⟩, Filter.Eventually.of_forall fun x => ?_⟩
  · unfold halfSign
    rw [integral_sub hi ho,integral_indicator_const _ hs,smul_eq_mul,hm,(sign_constant _).2]
    norm_num
  · by_cases hx : x ∈ s <;> norm_num [halfSign,Set.indicator,hx]

end Kasumi.FreeBoundary.Material
end
#print axioms Kasumi.FreeBoundary.Material.sign_domain
#print axioms Kasumi.FreeBoundary.Material.sign_velocity
#print axioms Kasumi.FreeBoundary.Material.sign_constant
#print axioms Kasumi.FreeBoundary.Material.sign_observation
#print axioms Kasumi.FreeBoundary.Material.sign_fluctuation
#print axioms Kasumi.FreeBoundary.Material.sign_integrals
#print axioms Kasumi.FreeBoundary.Material.cell_attainment
#print axioms Kasumi.FreeBoundary.Material.half_sign
