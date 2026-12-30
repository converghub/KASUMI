import ImpactCylinderRimSigns

/-! A quantitative stability inequality for centered designs. Optimal
momentum sensitivity forces every free speed to saturate the speed cap. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

variable {U : Quad} {D : Four → Rows} {E P M a : ℝ}

def deviation (a : ℝ) (U : Quad) (D : Four → Rows) (j : Four) :=
  transform U j - (4*a^2) • (D j).2.1

theorem stability (a : ℝ) (h : Width (centered U) E P M) (hd : Recovers U D) :
    (∑ j, sqv (deviation a U D j)) + 4*(12*a^2 - ∑ i, sqv (U i)) +
      32*a^4*sqv (D 0).2.1 ≤ 48*a^2*(a^2*P^2 - 1) := by
  simp only [deviation,sqv_difference,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,transform_norm,trace_pairing h hd]
  linarith only [mul_le_mul_of_nonneg_left (response_bound h hd)
    (show 0 ≤ 16*a^4 by positivity)]

theorem radius_sum (hc : Capped U a) : ∑ i, sqv (U i) ≤ 12*a^2 := by
  rw [Fin.sum_univ_four]
  linarith [hc 0,hc 1,hc 2,hc 3]

theorem limits_momentum (ha : 0 < a) (h : Width (centered U) E P M) (hc : Capped U a) :
    (1/a)^2 ≤ P^2 := by
  choose D hd using (fun j => measured_surjective h (signs j))
  have hk := stability a h (D:=D) hd
  have h₁ : 0 ≤ ∑ j, sqv (deviation a U D j) :=
    Finset.sum_nonneg fun _ _ => sqv_nonneg _
  have h₂ := mul_nonneg (show 0 ≤ 32*a^4 by positivity) (sqv_nonneg (D 0).2.1)
  have hm : 0 ≤ 48*a^2*(a^2*P^2 - 1) := by linarith [radius_sum hc]
  have he := nonneg_of_mul_nonneg_right hm (show 0 < 48*a^2 by positivity)
  rw [div_pow,one_pow,div_le_iff₀ (sq_pos_of_pos ha)]
  linarith

theorem equality_case (ha : 0 < a) (h : Width (centered U) E P M) (hc : Capped U a)
    (hd : Recovers U D) (hP : P^2 ≤ (1/a)^2) :
    transform U 0 = 0 ∧ (∀ j, transform U j = (4*a^2) • (D j).2.1) ∧
      ∀ i, sqv (U i) = 3*a^2 := by
  have hk := stability a h hd
  rw [div_pow,one_pow,le_div_iff₀ (sq_pos_of_pos ha)] at hP
  have h₀ := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 48*a^2 by positivity)
    (show a^2*P^2 - 1 ≤ 0 by linarith)
  have h₁ : 0 ≤ ∑ j, sqv (deviation a U D j) :=
    Finset.sum_nonneg fun _ _ => sqv_nonneg _
  have h₂ := mul_nonneg (show 0 ≤ 32*a^4 by positivity) (sqv_nonneg (D 0).2.1)
  have h₃ := radius_sum hc
  have he : ∑ j, sqv (deviation a U D j) = 0 := by linarith
  have ht (j : Four) : transform U j = (4*a^2) • (D j).2.1 := by
    have hh := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (f := fun i => sqv (deviation a U D i))
      (fun _ _ => sqv_nonneg _)).mp he j (Finset.mem_univ j)
    exact sub_eq_zero.mp (sqv_zero.mp hh)
  refine ⟨?_,ht,?_⟩
  · have hm : 32*a^4*sqv (D 0).2.1 = 0 := by linarith
    have hz := (mul_eq_zero.mp hm).resolve_left (by positivity)
    rw [ht,sqv_zero.mp hz,smul_zero]
  have hs : ∑ i, sqv (U i) = 12*a^2 := by linarith
  have ht' : ∑ i, (3*a^2 - sqv (U i)) = 0 := by
    rw [Finset.sum_sub_distrib,hs,Fin.sum_univ_four]
    ring
  intro i
  exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (f := fun j => 3*a^2 - sqv (U j)) (s := Finset.univ) (fun j _ => sub_nonneg.mpr (hc j))).mp
      ht' i (Finset.mem_univ _))).symm

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.stability
#print axioms Kasumi.Impact.Atlas.Cylinder.radius_sum
#print axioms Kasumi.Impact.Atlas.Cylinder.limits_momentum
#print axioms Kasumi.Impact.Atlas.Cylinder.equality_case
