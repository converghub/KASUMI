import medium_inertia

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The coefficient of the additional inner product may be zero.
The positive lower bound applies to the combined mass, not its added term. -/
structure Inertia (L : Kernel H) (b : Body) where
  weight : ℝ
  nonneg : 0 ≤ weight
  c : ℝ
  pos : 0 < c
  lower : ∀ v, c * ‖v‖^2 ≤ massForm L b v v + (weight-1)*⟪v,v⟫

variable {L : Kernel H} {b : Body} (I : Inertia L b)

def baseline (L : Kernel H) (b : Body) : Inertia L b where
  weight := 1
  nonneg := zero_le_one
  c := 1
  pos := one_pos
  lower v := by simpa using mass_lower L b v

def bilinear (v w : H) := massForm L b v w + (I.weight-1) * ⟪v,w⟫

def operator := massOp L b + (I.weight-1) • (hilbertPair : H →L[ℝ] H →L[ℝ] ℝ)

theorem op_apply (v w : H) : operator I v w = bilinear I v w := by
  rw [operator,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,massOp_apply]
  rfl

theorem mass_formula (v w : H) :
    bilinear I v w = I.weight * ⟪v,w⟫ + ∫ x, (∑ i, displ L v x i * displ L w x i) ∂b.mass := by
  unfold bilinear massForm
  ring

theorem baseline_form (L : Kernel H) (b : Body) (v w : H) :
    bilinear (baseline L b) v w = massForm L b v w := by
  simp [bilinear,baseline]

theorem swap (v w : H) : bilinear I v w = bilinear I w v := by
  unfold bilinear
  rw [mass_symm,real_inner_comm v w]

theorem positive_form (v : H) : I.c * ‖v‖^2 ≤ bilinear I v v := I.lower v

theorem coercive : IsCoercive (operator I) := by
  refine ⟨I.c,I.pos,fun v => ?_⟩
  rw [mul_assoc,← pow_two,op_apply]
  exact I.lower v

theorem metric_rate {v : ℝ → H} {t : ℝ} {a : H} (h : HasDerivAt v a t) :
    HasDerivAt (fun s => bilinear I (v s) (v s) / 2) (bilinear I a (v t)) t := by
  have hd := ((((operator I).hasFDerivAt.comp_hasDerivAt t h).clm_apply h).div_const 2)
  simpa only [Function.comp_apply,op_apply,swap I (v t) a,add_self_div_two] using hd

variable [CompleteSpace H]

def solveMass : H →L[ℝ] H :=
  (coercive I).continuousLinearEquivOfBilin.symm.toContinuousLinearMap

theorem solve_work (z w : H) : bilinear I (solveMass I z) w = ⟪z,w⟫ := by
  rw [← op_apply, ← (coercive I).continuousLinearEquivOfBilin_apply]
  simp [solveMass]

theorem solve_unique {v z : H} (h : ∀ w, bilinear I v w = ⟪z,w⟫) :
    v = solveMass I z := by
  have he : z = (coercive I).continuousLinearEquivOfBilin v :=
    (coercive I).unique_continuousLinearEquivOfBilin fun w =>
      (h w).symm.trans (op_apply I v w).symm
  rw [he]
  simp [solveMass]

theorem solve_bound (z : H) : ‖solveMass I z‖ ≤ ‖z‖ / I.c := by
  by_cases h : solveMass I z = 0
  · rw [h,norm_zero]
    exact div_nonneg (norm_nonneg _) I.pos.le
  apply (le_div_iff₀ I.pos).mpr
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  rw [mul_comm _ I.c,mul_assoc,← pow_two]
  exact (positive_form I _).trans ((solve_work I z _).le.trans (real_inner_le_norm _ _))

theorem baseline_inverse (L : Kernel H) (b : Body) :
    solveMass (baseline L b) = inverseMass L b := by
  ext v
  apply inverse_unique
  intro w
  rw [← baseline_form,solve_work]

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.op_apply
#print axioms Kasumi.FreeBoundary.Medium.mass_formula
#print axioms Kasumi.FreeBoundary.Medium.baseline_form
#print axioms Kasumi.FreeBoundary.Medium.swap
#print axioms Kasumi.FreeBoundary.Medium.positive_form
#print axioms Kasumi.FreeBoundary.Medium.coercive
#print axioms Kasumi.FreeBoundary.Medium.metric_rate
#print axioms Kasumi.FreeBoundary.Medium.solve_work
#print axioms Kasumi.FreeBoundary.Medium.solve_unique
#print axioms Kasumi.FreeBoundary.Medium.solve_bound
#print axioms Kasumi.FreeBoundary.Medium.baseline_inverse
