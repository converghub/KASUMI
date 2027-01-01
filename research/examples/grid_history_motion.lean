import grid_history_joint

noncomputable section
namespace Kasumi.Grid.Mesh.History
open Set Filter MeasureTheory
open scoped NNReal Topology

variable {I R : Type} [Fintype I] [Fintype R]
  {g : Mesh I R} {f : ℝ → Field I} {x y z : ℝ → State I} {t h C : ℝ}

/-- The energy only measures some displacements. To cover rigid modes
we integrate the velocity estimate together with the first residual. -/
def position (g : Mesh I R) (x : State I) := g.energyNorm (0,x.1)
def drift (g : Mesh I R) (h : ℝ) (z : ℝ → State I) :=
  ∫ t in (0:ℝ)..h, position g (z t)

theorem position_rate {A : Set ℝ} {u : State I} (hx : HasDerivWithinAt x u A t) :
    HasDerivWithinAt (fun s => ((0,(x s).1) : State I)) (0,u.1) A t := by
  have v : HasDerivWithinAt (fun s => (x s).1) u.1 A t := by
    have k := (hasFDerivAt_fst (𝕜 := ℝ) (p := x t)).comp_hasDerivWithinAt t hx
    exact k
  exact (hasDerivWithinAt_const t A (0 : Field I)).prodMk v

theorem position_split (g : Mesh I R) (u v : State I) :
    mixed g (0,u.1) (0,u.2 + v.1) = mixed g (0,u.1) u + mixed g (0,u.1) (0,v.1) := by
  have hz (r : R) : g.row 0 r = 0 := by simp [row]
  simp only [mixed, hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem continuous_position (g : Mesh I R) (hz : ContinuousOn z (Icc 0 h)) :
    ContinuousOn (fun s => position g (z s)) (Icc 0 h) :=
  continuous_integrand g (continuousOn_const.prodMk hz.fst)

theorem drift_nonneg (g : Mesh I R) (hh : 0 ≤ h) (z : ℝ → State I) : 0 ≤ drift g h z :=
  intervalIntegral.integral_nonneg hh fun _ _ => Real.sqrt_nonneg _

theorem drift_mono (g : Mesh I R) (hz : ContinuousOn z (Icc 0 h)) (ht : t ∈ Icc 0 h) :
    drift g t z ≤ drift g h z :=
  spend_mono g (continuousOn_const.prodMk hz.fst) ht

theorem position_bound {D : ℝ} (hy : Trial g h (fun _ => 0) y z)
    (hu : ∀ s ∈ Icc 0 h, g.energyNorm (y s) ≤ D) (ht : t ∈ Icc 0 h) :
    position g (y t) ≤ position g (y 0) + t * D + drift g t z := by
  have cy := trial_continuous hy
  have cq : ContinuousOn (fun s => g.square (0,(y s).1)) (Icc 0 h) :=
    (continuous_square g).comp_continuousOn (continuousOn_const.prodMk cy.fst)
  have cz := continuous_position g hy.1
  have ci : IntervalIntegrable (fun s => position g (z s)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact cz.mono (Icc_subset_Icc_right ht.2)
  have hi : 0 ≤ D := (Real.sqrt_nonneg _).trans (hu _ ht)
  have key : position g (y t) ≤ position g (y 0) +
      ∫ s in (0:ℝ)..t, D + position g (z s) := by
    refine derivative_bound (q' := fun s => mixed g (0,(y s).1) (0,(y s).2 + (z s).1))
      cq (continuousOn_const.add cz) (fun s _ => g.square_nonneg _) ?_ ?_
      (fun s _ => add_nonneg hi (Real.sqrt_nonneg _)) ht
    · intro s hs
      have u := (hy.2 s (interior_subset hs)).mono interior_subset
      exact square_deriv g (position_rate u)
    intro s hs
    dsimp only
    rw [position_split g (y s) (z s),mul_add]
    exact add_le_add
      ((mixed_le g (0,(y s).1) (y s)).trans
        (mul_le_mul_of_nonneg_left (hu s hs) (Real.sqrt_nonneg _))) (mixed_le g _ _)
  rw [intervalIntegral.integral_add intervalIntegrable_const ci,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← add_assoc] at key
  exact key

theorem position_component (g : Mesh I R) (u : State I) (i : I) :
    |u.1 i| ≤ position g u / Real.sqrt (g.mass i) := by
  rw [le_div_iff₀ (Real.sqrt_pos_of_pos (g.positive i))]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [mul_pow,sq_abs,Real.sq_sqrt (g.positive i).le,mul_comm,Real.sq_sqrt (g.square_nonneg (0,u.1))]
  unfold square
  exact (Finset.single_le_sum (f := fun j => g.mass j * (u.1 j)^2)
    (fun j _ => mul_nonneg (g.positive j).le (sq_nonneg _)) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
      mul_nonneg (g.elastic j) (sq_nonneg _)))

end Kasumi.Grid.Mesh.History
end

#print axioms Kasumi.Grid.Mesh.History.position_rate
#print axioms Kasumi.Grid.Mesh.History.position_split
#print axioms Kasumi.Grid.Mesh.History.continuous_position
#print axioms Kasumi.Grid.Mesh.History.drift_nonneg
#print axioms Kasumi.Grid.Mesh.History.drift_mono
#print axioms Kasumi.Grid.Mesh.History.position_bound
#print axioms Kasumi.Grid.Mesh.History.position_component
