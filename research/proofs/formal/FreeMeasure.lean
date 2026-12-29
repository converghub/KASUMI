import ThermalDual
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A single affine certificate bounds the observation error for arbitrary
probability laws. A finite pair of witnesses can be put on the same space
as two atomic laws, with the same measurements and target values. -/
noncomputable section
namespace Kasumi.Thermal.Free
open Finset PhaseAffine MeasureTheory

variable {X J : Type*} [MeasurableSpace X] [Fintype J]
  {μ : Measure X} [IsProbabilityMeasure μ] {f L : X → ℝ} {A : J → X → ℝ}
  {a r T : ℝ} {b ε y t : J → ℝ}

/-- Integrate the pointwise bias first, then charge the error of each
reading once. Neither independence nor a noise distribution is assumed. -/
theorem integral_bound (hf : Integrable f μ) (hA : ∀ j, Integrable (A j) μ)
    (hab : ∀ x, |f x - (a + ∑ j, b j * A j x)| + (∑ j, |b j| * ε j) ≤ r)
    (hy : ∀ j, |y j - ∫ x, A j x ∂μ| ≤ ε j) :
    |(∫ x, f x ∂μ) - (a + dot b y)| ≤ r := by
  let C := ∑ j, |b j| * ε j
  let z := fun j => ∫ x, A j x ∂μ
  have hs : ∀ j ∈ univ, Integrable (fun x => b j * A j x) μ :=
    fun j _ => (hA j).const_mul (b j)
  have hi := integrable_finset_sum univ (f:=fun j x => b j * A j x) hs
  have hc := integrable_const (μ:=μ) a
  let g := fun x => f x - (a + ∑ j, b j * A j x)
  have hg : Integrable g μ := hf.sub (hc.add hi)
  have he : (∫ x, g x ∂μ) = (∫ x, f x ∂μ) - (a + dot b z) := by
    unfold g
    rw [integral_sub (g:=fun x => a + ∑ j, b j * A j x) hf (hc.add hi),
      integral_add hc hi,
      integral_finset_sum univ (f:=fun j x => b j * A j x) hs]
    simp [integral_const_mul,dot,z]
  have bias : |(∫ x, f x ∂μ) - (a + dot b z)| ≤ r - C := by
    rw [←he]
    exact abs_integral_le_integral_abs.trans ((integral_mono hg.abs
      (integrable_const (r-C)) (fun x => le_sub_iff_add_le.mpr (hab x))).trans_eq (by simp))
  have noise : |dot b z - dot b y| ≤ C := by
    unfold dot
    rw [←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [←mul_sub,abs_mul,abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _)
  obtain ⟨p,q⟩ := abs_le.mp bias
  obtain ⟨u,v⟩ := abs_le.mp noise
  exact abs_le.mpr ⟨by linarith only [p,u],by linarith only [q,v]⟩

/-- No upper cutoff or moment bound on the nonnegative rate is needed. -/
theorem integrable_response (μ : Measure X) [IsFiniteMeasure μ]
    (hm : Measurable L) (hL : ∀ x, 0 ≤ L x) (ht : 0 ≤ T) :
    Integrable (fun x => response (L x) T) μ := by
  have h : Measurable (fun x => response (L x) T) :=
    measurable_const.sub (((measurable_const.mul hm).mul measurable_const).exp)
  refine (integrable_const (μ:=μ) (1 : ℝ)).mono' h.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have hn : -2 * L x * T ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hL x)) ht
  rw [Real.norm_eq_abs,response,abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hn))]
  exact sub_le_self _ (Real.exp_pos _).le

theorem response_bound (hm : Measurable L) (hL : ∀ x, 0 ≤ L x) (ht : ∀ j, 0 ≤ t j)
    (hT : 0 ≤ T)
    (hab : ∀ x, |response (L x) T - (a + ∑ j, b j * response (L x) (t j))| +
      (∑ j, |b j| * ε j) ≤ r)
    (hy : ∀ j, |y j - ∫ x, response (L x) (t j) ∂μ| ≤ ε j) :
    |(∫ x, response (L x) T ∂μ) - (a + dot b y)| ≤ r :=
  integral_bound (A:=fun j x => response (L x) (t j)) (integrable_response μ hm hL hT)
    (fun j => integrable_response μ hm hL (ht j)) hab hy

/-- Repetitions in the list of atoms are allowed. One law realizes the
weighted sum for every real observable, simultaneously. -/
theorem atomic {I : Type*} [Fintype I] [MeasurableSingletonClass X] {p : I → ℝ}
    (z : I → X) (hp : Prob p) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧
      ∀ f : X → ℝ, Integrable f ν ∧ (∫ x, f x ∂ν) = dot p (fun i => f (z i)) := by
  let d := fun i => ENNReal.ofReal (p i) • Measure.dirac (z i)
  refine ⟨∑ i, d i,⟨?_⟩,fun f => ?_⟩
  · rw [Measure.finset_sum_apply]
    simp only [d,Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => hp.1 i),hp.2,ENNReal.ofReal_one]
  have hd : ∀ i ∈ univ, Integrable f (d i) := fun _ _ =>
    integrable_dirac.smul_measure ENNReal.ofReal_ne_top
  refine ⟨integrable_finset_sum_measure.mpr hd,?_⟩
  rw [integral_finset_sum_measure hd]
  refine sum_congr rfl fun i _ => ?_
  unfold d
  rw [integral_smul_measure,integral_dirac,
    ENNReal.toReal_ofReal (hp.1 i),smul_eq_mul]

end Kasumi.Thermal.Free
#print axioms Kasumi.Thermal.Free.integral_bound
#print axioms Kasumi.Thermal.Free.integrable_response
#print axioms Kasumi.Thermal.Free.response_bound
#print axioms Kasumi.Thermal.Free.atomic
