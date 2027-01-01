import medium_balance

/-! The trial curve need only have right derivatives. Its acceleration is
checked against the weak momentum equation. Coercivity transfers this
dual residual using the certified mass lower bound c. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Set
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Defect (S : System H) (y d : State H) (ε : ℝ) : Prop :=
  y ∈ valid S ∧ dist d.1 y.2.1 ≤ ε ∧
  (∀ w : H, |bilinear S.inertia d.2.1 w + work S.L S.b y.1 w -
    ⟪applied S y.2.1 y.2.2,w⟫| ≤ S.inertia.c * ε * ‖w‖) ∧
  dist d.2.2 (changes S y.2.1 y.2.2) ≤ ε

structure Trial (S : System H) (T : ℝ) (y d : ℝ → State H) (ε : ℝ) : Prop where
  cont : ContinuousOn y (Icc 0 T)
  deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (d t) (Ici t) t
  residual : ∀ t ∈ Ico 0 T, Defect S (y t) (d t) ε

/-- An exact orthogonal split. No completeness of the set of tests is assumed. -/
theorem projected_norm {ι : Type*} {e : ι → H} (he : Orthonormal ℝ e)
    (s : Finset ι) (r : H) :
    ‖r‖^2 = (∑ i ∈ s, ⟪r,e i⟫^2) + ‖r - ∑ i ∈ s, ⟪r,e i⟫ • e i‖^2 := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (∑ i ∈ s, ⟪r,e i⟫ • e i),
    he.inner_sum, inner_sum]
  simp only [real_inner_smul_right, starRingEnd_apply, star_trivial, pow_two]
  ring

variable [CompleteSpace H]

theorem defect_bound (S : System H) {y d : State H} {ε : ℝ} (h : Defect S y d ε) :
    dist d (field S y) ≤ ε := by
  obtain ⟨hy,hq,hw,hz⟩ := h
  rw [Prod.dist_eq, Prod.dist_eq]
  refine max_le hq (max_le ?_ hz)
  let r := d.2.1 - acceleration S y
  rw [dist_eq_norm]
  change ‖r‖ ≤ ε
  by_cases hr : r = 0
  · rw [hr, norm_zero]
    exact dist_nonneg.trans hq
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hr)
  rw [← pow_two]
  apply le_of_mul_le_mul_left _ S.inertia.pos
  rw [← mul_assoc]
  apply (positive_form S.inertia r).trans
  have ha := (acceleration_iff S y hy (acceleration S y)).mpr rfl r
  have hh : bilinear S.inertia r r =
      bilinear S.inertia d.2.1 r - bilinear S.inertia (acceleration S y) r := by
    simp only [← op_apply]
    exact congrArg (fun f : H →L[ℝ] ℝ => f r)
      (map_sub (operator S.inertia) d.2.1 (acceleration S y))
  rw [hh]
  linarith only [ha, (le_abs_self _).trans (hw r)]

theorem approximate {S : System H} {T ε : ℝ} {y d : ℝ → State H} (h : Trial S T y d ε) :
    EvolveMotion.Approx (fun _ => field S) 0 T y d ε :=
  ⟨h.cont, h.deriv, fun t ht => defect_bound S (h.residual t ht)⟩

def residualVector (S : System H) (y d : State H) : H :=
  (coercive S.inertia).continuousLinearEquivOfBilin d.2.1 +
    stress S.L S.b y.1 - applied S y.2.1 y.2.2

theorem residual_test (S : System H) {y : State H} (hy : y ∈ valid S) (d : State H) (w : H) :
    ⟪residualVector S y d,w⟫ =
      bilinear S.inertia d.2.1 w + work S.L S.b y.1 w - ⟪applied S y.2.1 y.2.2,w⟫ := by
  rw [residualVector, inner_sub_left, inner_add_left,
    (coercive S.inertia).continuousLinearEquivOfBilin_apply,
    op_apply, stress_work S.L S.b hy]

/-- A finite orthonormal test set and an independent bound on its untested
complement certify the full weak residual. -/
theorem defect_of_projection (S : System H) {y d : State H} {ε τ : ℝ}
    (hy : y ∈ valid S) (hq : dist d.1 y.2.1 ≤ ε)
    (hz : dist d.2.2 (changes S y.2.1 y.2.2) ≤ ε)
    {ι : Type*} {e : ι → H} (he : Orthonormal ℝ e) (s : Finset ι)
    (htail : ‖residualVector S y d - ∑ i ∈ s, ⟪residualVector S y d,e i⟫ • e i‖ ≤ τ)
    (htest : (∑ i ∈ s, (bilinear S.inertia d.2.1 (e i) + work S.L S.b y.1 (e i) -
      ⟪applied S y.2.1 y.2.2,e i⟫)^2) + τ^2 ≤ (S.inertia.c * ε)^2) : Defect S y d ε := by
  have hr : ‖residualVector S y d‖ ≤ S.inertia.c * ε := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg S.inertia.pos.le (dist_nonneg.trans hq))).mp
    rw [projected_norm he s]
    simp_rw [← residual_test S hy] at htest
    exact (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) htail 2)).trans htest
  refine ⟨hy,hq,fun w => ?_,hz⟩
  rw [← residual_test S hy]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

/-- Any finite collection of tests can miss an arbitrarily large state
residual in an infinite-dimensional space. Both other balances hold exactly. -/
theorem insufficient_tests (S : System H) {y : State H} (hy : y ∈ valid S)
    (hH : ¬ FiniteDimensional ℝ H) (s : Finset H) (ε : ℝ) :
    ∃ d : State H, d.1 = y.2.1 ∧ d.2.2 = changes S y.2.1 y.2.2 ∧
      (∀ w ∈ s, bilinear S.inertia d.2.1 w + work S.L S.b y.1 w =
        ⟪applied S y.2.1 y.2.2,w⟫) ∧ ε < dist d (field S y) := by
  let V := Submodule.span ℝ (s : Set H)
  have hV : Vᗮ ≠ ⊥ := fun h => hH ⟨⟨s, Submodule.orthogonal_eq_bot_iff.mp h⟩⟩
  obtain ⟨u,hu,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  let a := solveMass S.inertia u
  have ha : a ≠ 0 := by
    intro h
    have hi : operator S.inertia a u = ⟪u,u⟫ :=
      (op_apply S.inertia a u).trans (solve_work S.inertia u u)
    rw [h, map_zero, ContinuousLinearMap.zero_apply] at hi
    exact hne (inner_self_eq_zero.mp hi.symm)
  let c := (|ε| + 1) / ‖a‖
  have hc : 0 < c := div_pos (by positivity) (norm_pos_iff.mpr ha)
  refine ⟨(y.2.1, acceleration S y + c • a, changes S y.2.1 y.2.2), rfl, rfl, ?_, ?_⟩
  · intro w hw
    have hw' : ⟪u,w⟫ = 0 := (V.mem_orthogonal' u).mp hu w (Submodule.subset_span hw)
    have hzero : operator S.inertia a w = 0 :=
      (op_apply S.inertia a w).trans ((solve_work S.inertia u w).trans hw')
    have hacc := (acceleration_iff S y hy (acceleration S y)).mpr rfl w
    simp only [← op_apply, map_add, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, hzero, smul_zero, add_zero]
    rw [op_apply]
    exact hacc
  · rw [Prod.dist_eq, Prod.dist_eq]
    apply lt_of_lt_of_le _ ((le_max_left ..).trans (le_max_right ..))
    change ε < dist (acceleration S y + c • a) (acceleration S y)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    dsimp [c]
    rw [div_mul_cancel₀ _ (norm_pos_iff.mpr ha).ne']
    exact (le_abs_self _).trans_lt (lt_add_one _)

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.projected_norm
#print axioms Kasumi.FreeBoundary.Medium.defect_bound
#print axioms Kasumi.FreeBoundary.Medium.approximate
#print axioms Kasumi.FreeBoundary.Medium.residual_test
#print axioms Kasumi.FreeBoundary.Medium.defect_of_projection
#print axioms Kasumi.FreeBoundary.Medium.insufficient_tests
