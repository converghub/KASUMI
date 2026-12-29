import ImpactReinforcedSmooth
import ImpactArmourBound

/-! The squared Frobenius norm supplies an objective compact cutoff.
The mismatch energy is a second objective nonnegative potential that
vanishes on the entire tilt family. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open scoped ContDiff
open Finset

def frobenius : Material where
  W := fun F => contract F F
  P := fun F => (2:ℝ) • F
  potential := by
    intro F t B ht
    apply HasDerivAt.sum (u := univ)
    intro i _
    apply HasDerivAt.sum (u := univ)
    intro j _
    apply ((ht i j).mul (ht i j)).congr_deriv
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

theorem contract_sum (F : Mat) : contract F F = ∑ j, gram F F j j := sum_comm

theorem coordinate_smooth (i j : Axis) : ContDiff ℝ ∞ (fun F : Mat => F i j) :=
  (contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ Vec i)

theorem gram_smooth (i j : Axis) : ContDiff ℝ ∞ (fun F : Mat => gram F F i j) :=
  ContDiff.sum (s := univ) fun l _ => (coordinate_smooth l i).mul (coordinate_smooth l j)

theorem frobenius_physical : Physical frobenius := by
  refine ⟨?_,?_,fun F => CrystalStability.square_nonneg F⟩
  · simp only [frobenius,contract_sum]
    exact ContDiff.sum (s := univ) fun j _ => gram_smooth j j
  intro Q F hQ _
  simp only [frobenius,contract_sum,gram_frame Q F hQ]

theorem norm_bound (F : Mat) : ‖F‖^2 ≤ frobenius.W F := by
  have h (i j : Axis) : F i j ^ 2 ≤ contract F F := by
    rw [sq]
    exact (single_le_sum (f := fun a : Axis => F i a * F i a)
      (fun _ _ => mul_self_nonneg _) (mem_univ j)).trans
        (single_le_sum (f := fun b => ∑ a, F b a * F b a)
          (fun _ _ => sum_nonneg (fun _ _ => mul_self_nonneg _)) (mem_univ i))
  rw [←Real.le_sqrt (norm_nonneg _) (frobenius_physical.nonneg F),
    pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro j
  rw [Real.norm_eq_abs,Real.le_sqrt (abs_nonneg _) (frobenius_physical.nonneg F),sq_abs]
  exact h _ _

theorem frobenius_compact (R : ℝ) : IsCompact {F | frobenius.W F ≤ R} := by
  apply (isCompact_closedBall (0:Mat) (Real.sqrt R)).of_isClosed_subset
    (isClosed_le frobenius_physical.smooth.continuous continuous_const)
  intro F hF
  rw [Metric.mem_closedBall,dist_zero_right,
    Real.le_sqrt (norm_nonneg _) ((frobenius_physical.nonneg F).trans hF)]
  exact (norm_bound F).trans hF

theorem frobenius_tilt (J G : ℝ) : frobenius.W (Rail.tilt J G) = J^2 + 2 + G^2 := by
  simp [frobenius,contract,Rail.tilt,Fin.sum_univ_three]
  ring

theorem jac_smooth : ContDiff ℝ ∞ jac := by
  have h (i j : Axis) := coordinate_smooth i j
  unfold jac
  simp only [Matrix.det_fin_three,Matrix.of_apply]
  repeat' first | apply ContDiff.add | apply ContDiff.sub | apply ContDiff.mul | apply ContDiff.neg | exact h _ _

theorem mismatch_smooth (i j : Axis) : ContDiff ℝ ∞ (fun F : Mat => Rail.mismatch F i j) := by
  apply (gram_smooth i j).sub (g := fun F : Mat => Rail.target (jac F) (gram F F 1 2) i j)
  fin_cases i <;> fin_cases j
  · exact jac_smooth.pow 2
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const.add ((gram_smooth 1 2).pow 2)
  · exact gram_smooth 1 2
  · exact contDiff_const
  · exact gram_smooth 1 2
  · exact contDiff_const

def discrepancy (k : ℝ) : Material where
  W := fun F => Rail.reinforced k F - Rail.store k F
  P := fun F => Rail.reinforcedPiola k F - Rail.piola k F
  potential := by
    intro F t H ht
    apply ((Rail.reinforced_potential k F t H ht).sub (Rail.potential k F t H ht)).congr_deriv
    simp only [contract,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem discrepancy_value (k : ℝ) (F : Mat) :
    (discrepancy k).W F = k/2 * contract (Rail.mismatch F) (Rail.mismatch F) := by
  simp only [discrepancy,Rail.reinforced,add_sub_cancel_left]

theorem discrepancy_physical {k : ℝ} (hk : 0 < k) : Physical (discrepancy k) := by
  refine ⟨?_,?_,?_⟩
  · have he : (discrepancy k).W = fun F => k/2 * contract (Rail.mismatch F) (Rail.mismatch F) :=
      funext (discrepancy_value k)
    rw [he]
    exact contDiff_const.mul
      (ContDiff.sum (s := univ) fun i _ => ContDiff.sum (s := univ) fun j _ =>
        (mismatch_smooth i j).mul (mismatch_smooth i j))
  · intro Q F hQ hJ
    simp only [discrepancy,Rail.reinforced_objective k Q F hQ hJ,Rail.objective k Q F hQ]
  intro F
  rw [discrepancy_value]
  exact mul_nonneg (half_pos hk).le (CrystalStability.square_nonneg _)

theorem discrepancy_zero (k J G : ℝ) : (discrepancy k).W (Rail.tilt J G) = 0 := by
  simp [discrepancy,Rail.reinforced_tilt]

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.contract_sum
#print axioms Kasumi.Impact.Atlas.Reinforced.coordinate_smooth
#print axioms Kasumi.Impact.Atlas.Reinforced.gram_smooth
#print axioms Kasumi.Impact.Atlas.Reinforced.frobenius_physical
#print axioms Kasumi.Impact.Atlas.Reinforced.norm_bound
#print axioms Kasumi.Impact.Atlas.Reinforced.frobenius_compact
#print axioms Kasumi.Impact.Atlas.Reinforced.frobenius_tilt
#print axioms Kasumi.Impact.Atlas.Reinforced.jac_smooth
#print axioms Kasumi.Impact.Atlas.Reinforced.mismatch_smooth
#print axioms Kasumi.Impact.Atlas.Reinforced.discrepancy_value
#print axioms Kasumi.Impact.Atlas.Reinforced.discrepancy_physical
#print axioms Kasumi.Impact.Atlas.Reinforced.discrepancy_zero
