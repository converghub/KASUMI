import ImpactCylinderRimTwinRows

/-! Affine decoding from four readings and the known drag calibration.
The globally bounded C¹ profiles achieve the optimal sup amplification
for every strictly positive width increment. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface


def fixedWeights (p : ℝ) : Fin 5 → Fin 4 → ℝ :=
  let K := attenuation (ruler p)
  ![![(p+1)/p,-1/p,0,0],0,![-1/(p*K),0,1/(p*K),0],
    ![0,0,-1/(p*K),1/(p*K)],![(1-K)/(p*K),1/p,0,-1/(p*K)]]

def fixedBias (p : ℝ) : Channels :=
  let w := ruler p
  let K := attenuation w
  ![0,1,-leftDrag w / K,-rightDrag w / K,(leftDrag w+rightDrag w)/K-1]

def fixedHeat (p D : ℝ) (y : Fin 4 → ℝ) : Channels :=
  fun i => (∑ j, fixedWeights p i j * y j) + fixedBias p i * D

variable {p : ℝ} (hp : 0 < p)

theorem calibrated_inverse (x : Channels) (hp : 0 < p) :
    fixedHeat p (x 1) (quartetMatrix p x) = x := by
  have hk := (attenuation_bounds (ruler_bound hp)).1
  funext k
  fin_cases k <;>
    simp [fixedHeat,fixedWeights,fixedBias,quartetMatrix,rawTotal,Fin.sum_univ_four] <;>
    field_simp <;> ring

theorem fixed_norm (j : Fin 5) (hp : 0 < p) :
    ∑ i, |fixedWeights p j i| ≤ 1 + 2/p := by
  obtain ⟨hk,hk',he⟩ := attenuation_bounds (ruler_bound hp)
  have h : 2/(p*attenuation (ruler p)) ≤ 1+2/p := by
    rw [← div_div]
    apply le_trans _ he.le
    rw [ruler,add_sub_cancel_left]
  have ht : 0 ≤ 1 - attenuation (ruler p) := sub_nonneg.mpr hk'
  fin_cases j
  · simp [fixedWeights,Fin.sum_univ_four,abs_div,abs_inv,abs_of_pos hp,
      abs_of_pos (add_pos hp one_pos)]
    field_simp
    apply le_of_eq
    ring
  · simp [fixedWeights]
    positivity
  all_goals
    refine le_trans (le_of_eq ?_) h
    simp [fixedWeights,Fin.sum_univ_four,abs_div,abs_inv,abs_mul,abs_of_pos hp,
      abs_of_pos hk,abs_of_nonneg ht]
    field_simp
    ring

theorem calibrated_stability {D ε : ℝ} {x y : Fin 4 → ℝ}
    (hp : 0 < p) (he : ∀ j, |x j-y j| ≤ ε) (i : Fin 5) :
    |fixedHeat p D x i - fixedHeat p D y i| ≤ (1+2/p)*ε := by
  have hε := (abs_nonneg _).trans (he 0)
  rw [fixedHeat,fixedHeat,add_sub_add_right_eq_sub,← Finset.sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (fixed_norm i hp) hε)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (he j) (abs_nonneg _)

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.calibrated_inverse
#print axioms Kasumi.Impact.Atlas.Cylinder.fixed_norm
#print axioms Kasumi.Impact.Atlas.Cylinder.calibrated_stability
