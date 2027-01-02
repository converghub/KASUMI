import medium_tail_certificate

/-! The mass projection uses the actual inertia, including its off-diagonal
terms. Its stability and approximation constants are independent of the
dimension and conditioning of the chosen coordinate basis. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Tail
open scoped RealInnerProductSpace NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (S : System H) (V : Submodule ℝ H)

def restrictedMass : V →L[ℝ] V →L[ℝ] ℝ :=
  (operator S.inertia).bilinearComp V.subtypeL V.subtypeL

theorem restricted_coercive : IsCoercive (restrictedMass S V) := by
  refine ⟨S.inertia.c,S.inertia.pos,fun v => ?_⟩
  change S.inertia.c * ‖(v : H)‖ * ‖(v : H)‖ ≤ operator S.inertia v v
  rw [mul_assoc,← pow_two,op_apply]
  exact positive_form _ _

def ritzFactor : ℝ≥0 :=
  ⟨‖operator S.inertia‖ / S.inertia.c, div_nonneg (norm_nonneg (operator S.inertia)) S.inertia.pos.le⟩

variable [CompleteSpace H] [FiniteDimensional ℝ V]

def ritz : H →L[ℝ] H :=
  V.subtypeL.comp
    ((restricted_coercive S V).continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
      (V.orthogonalProjection.comp
        (coercive S.inertia).continuousLinearEquivOfBilin.toContinuousLinearMap))

theorem ritz_mem (a : H) : ritz S V a ∈ V := by
  unfold ritz
  exact Submodule.coe_mem _

theorem ritz_test (a : H) {w : H} (hw : w ∈ V) :
    bilinear S.inertia (ritz S V a) w = bilinear S.inertia a w := by
  let T := (restricted_coercive S V).continuousLinearEquivOfBilin
  let b := (coercive S.inertia).continuousLinearEquivOfBilin a
  rw [← op_apply,← op_apply]
  change restrictedMass S V (T.symm (V.orthogonalProjection b)) ⟨w,hw⟩ = _
  rw [← (restricted_coercive S V).continuousLinearEquivOfBilin_apply]
  change ⟪T (T.symm (V.orthogonalProjection b)), (⟨w,hw⟩ : V)⟫ = _
  rw [T.apply_symm_apply,Submodule.inner_orthogonalProjection_eq_of_mem_right]
  exact (coercive S.inertia).continuousLinearEquivOfBilin_apply a w

omit [CompleteSpace H] in
/-- Coercivity transfers a bound on the virtual work to the Hilbert norm. -/
theorem ritz_control (u v : H)
    (h : bilinear S.inertia u u ≤ bilinear S.inertia v u) :
    ‖u‖ ≤ ritzFactor S * ‖v‖ := by
  by_cases hz : u = 0
  · rw [hz,norm_zero]; exact mul_nonneg (ritzFactor S).coe_nonneg (norm_nonneg _)
  change ‖u‖ ≤ ‖operator S.inertia‖ / S.inertia.c * ‖v‖
  rw [div_mul_eq_mul_div,le_div_iff₀ S.inertia.pos]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  rw [mul_comm _ S.inertia.c,mul_assoc S.inertia.c,← pow_two]
  rw [← op_apply S.inertia v u] at h
  exact (positive_form _ _).trans (h.trans
    ((le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans
      ((operator S.inertia).le_opNorm₂ v u))))

theorem ritz_lip : LipschitzWith (ritzFactor S) (ritz S V) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact ritz_control S _ (a-b) (ritz_test S V _ (ritz_mem S V _)).le

/-- A comparison with any member of the trial space, with no loss of one
additional unit in the projection constant. -/
theorem ritz_error (a : H) {b : H} (hb : b ∈ V) :
    dist (ritz S V a) a ≤ ritzFactor S * dist b a := by
  rw [dist_eq_norm,dist_eq_norm]
  apply ritz_control
  let u := ritz S V a - a
  have ortho (w : H) (hw : w ∈ V) : operator S.inertia u w = 0 := by
    unfold u
    rw [map_sub,ContinuousLinearMap.sub_apply,op_apply,op_apply,ritz_test S V a hw,sub_self]
  rw [swap S.inertia (b-a),← op_apply,← op_apply]
  change operator S.inertia u (ritz S V a - a) ≤ operator S.inertia u (b - a)
  rw [map_sub (operator S.inertia u),map_sub (operator S.inertia u),ortho _ (ritz_mem S V a),ortho _ hb]

theorem ritz_fixed {a : H} (ha : a ∈ V) : ritz S V a = a := by
  have h := ritz_error S V a ha
  rw [dist_self,mul_zero] at h
  exact dist_eq_zero.mp (le_antisymm h dist_nonneg)

end Kasumi.FreeBoundary.Medium.Tail
end
#print axioms Kasumi.FreeBoundary.Medium.Tail.restricted_coercive
#print axioms Kasumi.FreeBoundary.Medium.Tail.ritz_mem
#print axioms Kasumi.FreeBoundary.Medium.Tail.ritz_test
#print axioms Kasumi.FreeBoundary.Medium.Tail.ritz_control
#print axioms Kasumi.FreeBoundary.Medium.Tail.ritz_lip
#print axioms Kasumi.FreeBoundary.Medium.Tail.ritz_error
#print axioms Kasumi.FreeBoundary.Medium.Tail.ritz_fixed
