import ImpactCylinderRimHadamard

/-! Adversarial signs at the center and free frames bound the inverse's
momentum components. Retaining the slack term yields a rigidity statement. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

variable {U : Quad} {D : Four → Rows} {E P M : ℝ}

theorem center_map (hd : Recovers U D) :
    measurements (centered U) ((1,0,0) - D 0) = centerOnly := by
  rw [map_sub,hd 0]
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [measurements,evaluate,dot,signs,centerOnly]
  simp [measurements,evaluate,dot,signs,centerOnly]
  fin_cases k <;> norm_num [hadamard]

theorem signs_bound (j : Four) (i : Fin 5) :
    |signs j i + centerOnly i| ≤ 1 ∧ |signs j i - centerOnly i| ≤ 1 := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [signs,centerOnly]
  simp only [signs,centerOnly,Fin.cons_succ]
  fin_cases j <;> fin_cases k <;> norm_num [hadamard]

theorem paired_limits (h : Width (centered U) E P M) (hd : Recovers U D) (j : Four) :
    sqv (D j).2.1 + sqv (D 0).2.1 ≤ P^2 := by
  let z : Rows := (1,0,0) - D 0
  have h₁ : ∀ i, |evaluate (D j + z) (centered U i)| ≤ 1 := by
    intro i
    rw [show evaluate (D j + z) (centered U i) = measurements (centered U) (D j + z) i from rfl,
      map_add,hd j,center_map hd]
    exact (signs_bound j i).1
  have h₂ : ∀ i, |evaluate (D j - z) (centered U i)| ≤ 1 := by
    intro i
    rw [show evaluate (D j - z) (centered U i) = measurements (centered U) (D j - z) i from rfl,
      map_sub,hd j,center_map hd]
    exact (signs_bound j i).2
  have t := add_le_add (h _ h₂).momentum (h _ h₁).momentum
  simp only [z,Prod.snd_sub,Prod.fst_sub,Prod.snd_add,Prod.fst_add,zero_sub,sub_neg_eq_add,
    ← sub_eq_add_neg,sqv_parallelogram] at t
  linarith

theorem response_bound (h : Width (centered U) E P M) (hd : Recovers U D) :
    (∑ j, sqv (D j).2.1) + 2*sqv (D 0).2.1 ≤ 3*P^2 := by
  rw [Fin.sum_univ_four]
  linarith [paired_limits h hd 1,paired_limits h hd 2,paired_limits h hd 3]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.center_map
#print axioms Kasumi.Impact.Atlas.Cylinder.signs_bound
#print axioms Kasumi.Impact.Atlas.Cylinder.paired_limits
#print axioms Kasumi.Impact.Atlas.Cylinder.response_bound
