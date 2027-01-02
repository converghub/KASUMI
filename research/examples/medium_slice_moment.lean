import medium_slice

/-! Near rest, the reciprocal pressure cancels the linear volume change.
Integrating its cubic minorant on the symmetric cube leaves the quadratic
moment. The logarithmic lower bound controls the opposite regime. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled Set MeasureTheory

theorem slice_rest : (∫ _x : Vec, (2:ℝ) ∂lake.vol) = 16 := by
  rw [lake_slice (fun _ => (2:ℝ)),intervalIntegral.integral_const,smul_eq_mul]
  norm_num

theorem slice_integrable (s : ℝ) (hs : |s| < 1) :
    IntervalIntegrable (fun x => (1 + s*x)⁻¹) volume (-1:ℝ) 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).inv₀
    fun _ hx => (slice_positive hs (abs_le.mpr hx)).ne'

theorem slice_energy (s : ℝ) (hs : |s| < 1) :
    (∫ x : Vec, ((1 + s * x 0)⁻¹ + (1 + s * x 0)) ∂lake.vol) =
      8 + 4 * ∫ z in (-1:ℝ)..1, (1 + s*z)⁻¹ := by
  have hd (x : ℝ) (_ : x ∈ uIcc (-1:ℝ) 1) :
      HasDerivAt (fun y => y + s*y^2/2) (1 + s*x) x := by
    have d := hasDerivAt_id' x
    exact (d.add (((d.pow 2).const_mul s).div_const 2)).congr_deriv (by norm_num; ring)
  have hc : Continuous (fun x : ℝ => 1 + s*x) := by fun_prop
  rw [lake_slice (fun z => (1 + s*z)⁻¹ + (1 + s*z)),
    intervalIntegral.integral_add (slice_integrable s hs) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  ring

theorem slice_barrier_full (s : ℝ) (hs : |s| < 1) :
    8 + 4 * -Real.log (1 - |s|) ≤ ∫ x : Vec, ((1 + s * x 0)⁻¹ + (1 + s * x 0)) ∂lake.vol := by
  rw [slice_energy s hs,← lake_slice (fun z => (1 + s*z)⁻¹)]
  exact add_le_add le_rfl (slice_barrier_four s hs)

theorem slice_quadratic (s : ℝ) (hs : |s| < 1) :
    16 + (8/3)*s^2 ≤ ∫ x : Vec, ((1 + s * x 0)⁻¹ + (1 + s * x 0)) ∂lake.vol := by
  let P := fun x : ℝ => 1 - s*x + (s*x)^2 - (s*x)^3
  have hp : Continuous P := by unfold P; fun_prop
  have hd (x : ℝ) (_ : x ∈ uIcc (-1:ℝ) 1) :
      HasDerivAt (fun y => y - s*y^2/2 + s^2*y^3/3 - s^3*y^4/4) (P x) x := by
    have d := hasDerivAt_id' x
    refine (((d.sub (((d.pow 2).const_mul s).div_const 2)).add
      (((d.pow 3).const_mul (s^2)).div_const 3)).sub
      (((d.pow 4).const_mul (s^3)).div_const 4)).congr_deriv ?_
    unfold P
    norm_num
    ring
  have hm (x) (hx : x ∈ Icc (-1:ℝ) 1) : P x ≤ (1 + s*x)⁻¹ := by
    rw [← one_div,le_div_iff₀ (slice_positive hs (abs_le.mpr hx))]
    unfold P
    linarith only [sq_nonneg ((s*x)^2)]
  have he := intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 1)
    (hp.intervalIntegrable _ _) (slice_integrable s hs) hm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hp.intervalIntegrable _ _)] at he
  rw [slice_energy s hs]
  linarith only [he]

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.slice_rest
#print axioms Kasumi.FreeBoundary.Medium.slice_integrable
#print axioms Kasumi.FreeBoundary.Medium.slice_energy
#print axioms Kasumi.FreeBoundary.Medium.slice_barrier_full
#print axioms Kasumi.FreeBoundary.Medium.slice_quadratic
