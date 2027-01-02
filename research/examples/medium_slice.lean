import medium_lake
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-! A nonuniform axial compression can reach zero determinant first
on a face of zero volume. The reciprocal determinant still has an
integral that diverges logarithmically at either face. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled Set MeasureTheory

theorem lake_slice (f : ℝ → ℝ) :
    (∫ x : Vec, f (x 0) ∂lake.vol) = 4 * ∫ z in (-1:ℝ)..1, f z := by
  have he : lake.region = univ.pi (fun _ : Axis => Icc (-1:ℝ) 1) := by
    ext x
    change x ∈ Metric.closedBall (0 : Vec) 1 ↔ _
    simp [Metric.mem_closedBall,pi_norm_le_iff_of_nonneg zero_le_one,Real.norm_eq_abs,
      abs_le,mem_pi,Pi.le_def,forall_and]
  let μ := (volume : Measure ℝ).restrict (Icc (-1:ℝ) 1)
  let ν := Measure.pi (fun _ : Fin 2 => μ)
  have hp := measurePreserving_piFinSuccAbove (α:=fun _ : Fin 3 => ℝ) (fun _ => μ) 0
  have hv : ν.real univ = 4 := by
    rw [measureReal_def,show ν = Measure.pi (fun _ : Fin 2 => μ) from rfl,
      Measure.pi_univ,Fin.prod_univ_two,ENNReal.toReal_mul]
    norm_num [μ,Real.volume_Icc]
  rw [Body.vol,he,volume_pi,Measure.restrict_pi_pi]
  calc
    _ = ∫ y : ℝ × (Fin 2 → ℝ), f y.1 ∂μ.prod ν := hp.integral_comp' (fun y => f y.1)
    _ = _ := by
      rw [integral_fun_fst,hv,smul_eq_mul,intervalIntegral.integral_of_le (by norm_num),
        ← integral_Icc_eq_integral_Ioc]

theorem slice_positive {s x : ℝ} (hs : |s| < 1) (hx : |x| ≤ 1) : 0 < 1 + s*x := by
  have hm : |s*x| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg s) hx).trans_lt hs
  linarith [(abs_lt.mp hm).1]

theorem slice_identity (s : ℝ) (hs : |s| < 1) :
    |s| * (∫ x : Vec, (1 + s * x 0)⁻¹ ∂lake.vol) =
      4 * (Real.log (1 + |s|) - Real.log (1 - |s|)) := by
  have h : (-1:ℝ) ≤ 1 := by norm_num
  have hp (x) (hx : x ∈ uIcc (-1:ℝ) 1) : 0 < 1 + s*x := by
    rw [uIcc_of_le h] at hx
    exact slice_positive hs (abs_le.mpr hx)
  have hd (x) (hx : x ∈ uIcc (-1:ℝ) 1) :
      HasDerivAt (fun y => Real.log (1 + s*y)) (s * (1 + s*x)⁻¹) x := by
    simpa only [mul_one,div_eq_mul_inv] using
      ((((hasDerivAt_id' x).const_mul s).const_add 1).log (hp x hx).ne')
  have hc : ContinuousOn (fun x => s * (1 + s*x)⁻¹) (uIcc (-1:ℝ) 1) :=
    continuousOn_const.mul ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).inv₀
      fun x hx => (hp x hx).ne')
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  rw [intervalIntegral.integral_const_mul,mul_one,mul_neg_one,← sub_eq_add_neg] at he
  rw [lake_slice (fun z => (1 + s*z)⁻¹)]
  rcases le_total 0 s with h₀|h₀
  · rw [abs_of_nonneg h₀,← he]
    ring
  · rw [abs_of_nonpos h₀,sub_neg_eq_add,← sub_eq_add_neg]
    linear_combination -4 * he

theorem slice_barrier_four (s : ℝ) (hs : |s| < 1) :
    4 * -Real.log (1 - |s|) ≤ ∫ x : Vec, (1 + s * x 0)⁻¹ ∂lake.vol := by
  have hp : 0 ≤ ∫ x : Vec, (1 + s * x 0)⁻¹ ∂lake.vol := by
    rw [lake_slice (fun z => (1 + s*z)⁻¹)]
    refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by norm_num) ?_)
    intro x hx
    exact inv_nonneg.mpr (slice_positive hs (abs_le.mpr hx)).le
  have hu := mul_le_of_le_one_left hp hs.le
  rw [slice_identity s hs] at hu
  linarith [Real.log_nonneg (le_add_of_nonneg_right (a:=1) (abs_nonneg s))]

theorem slice_barrier (s : ℝ) (hs : |s| < 1) :
    -Real.log (1 - |s|) ≤ ∫ x : Vec, (1 + s * x 0)⁻¹ ∂lake.vol := by
  linarith [slice_barrier_four s hs,Real.log_nonpos (sub_nonneg.mpr hs.le)
    (sub_le_self 1 (abs_nonneg s))]

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.lake_slice
#print axioms Kasumi.FreeBoundary.Medium.slice_positive
#print axioms Kasumi.FreeBoundary.Medium.slice_identity
#print axioms Kasumi.FreeBoundary.Medium.slice_barrier_four
#print axioms Kasumi.FreeBoundary.Medium.slice_barrier
