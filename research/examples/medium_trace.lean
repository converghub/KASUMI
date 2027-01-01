import medium_inertia

/-! A single integral controls the physical mass on every finite orthonormal
family. A positive uniform lower bound on that mass forces finite dimension. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled MeasureTheory
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (L : Kernel H) (b : Body)

/-- Apply Bessel's inequality to each component of the evaluation kernel
before integrating over the reference body. -/
theorem mass_trace_bound {ι : Type*} {v : ι → H} (hv : Orthonormal ℝ v) (s : Finset ι) :
    ∑ j ∈ s, (massForm L b (v j) (v j) - ⟪v j,v j⟫) ≤
      ∫ x, ∑ i, ‖L.e i x‖^2 ∂b.mass := by
  have hi (j : ι) (_ : j ∈ s) :
      Integrable (fun x => ∑ i, displ L (v j) x i * displ L (v j) x i) b.mass := by
    apply mass_integrable
    apply continuous_finset_sum
    intro i _
    have he : Continuous (fun x => displ L (v j) x i) :=
      (L.smooth i).continuous.inner continuous_const
    exact he.mul he
  simp only [massForm, add_sub_cancel_left]
  rw [← integral_finset_sum s hi]
  refine integral_mono (integrable_finset_sum s hi) (mass_integrable b ?_) ?_
  · exact continuous_finset_sum _ fun i _ => (L.smooth i).continuous.norm.pow 2
  intro x
  dsimp only
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [displ, real_inner_comm (L.e i x), Real.norm_eq_abs, sq_abs, ← pow_two]
    using hv.sum_inner_products_le (s := s) (L.e i x)

/-- The floor is only required along the selected directions. -/
theorem card_mul_mass_floor_le {ι : Type*} {v : ι → H} (hv : Orthonormal ℝ v) (s : Finset ι)
    {c : ℝ} (h : ∀ j ∈ s, c ≤ massForm L b (v j) (v j) - ⟪v j,v j⟫) :
    s.card * c ≤ ∫ x, ∑ i, ‖L.e i x‖^2 ∂b.mass := by
  apply le_trans _ (mass_trace_bound L b hv s)
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h

/-- The reference mass by itself cannot be coercive in infinite dimension.
Only the span of the resulting finite family needs to be complete. -/
theorem finite_of_mass_floor {c : ℝ} (hc : 0 < c)
    (h : ∀ v : H, c * ‖v‖^2 ≤ massForm L b v v - ⟪v,v⟫) : FiniteDimensional ℝ H := by
  obtain ⟨w, _, hw, hmax⟩ := exists_maximal_orthonormal (orthonormal_empty ℝ H)
  have hf : w.Finite := by
    by_contra hinf
    haveI : Infinite w := Set.infinite_coe_iff.mpr hinf
    obtain ⟨n, hn⟩ := exists_nat_gt ((∫ x, ∑ i, ‖L.e i x‖^2 ∂b.mass) / c)
    obtain ⟨s, hs⟩ := Finset.exists_card_eq (α := w) n
    rw [← hs, div_lt_iff₀ hc] at hn
    apply not_le_of_gt hn
    apply card_mul_mass_floor_le L b hw s
    intro j _
    simpa only [hw.1 j, one_pow, mul_one] using h j
  rw [maximal_orthonormal_iff_orthogonalComplement_eq_bot hw] at hmax
  haveI := FiniteDimensional.span_of_finite ℝ hf
  haveI := FiniteDimensional.complete ℝ (Submodule.span ℝ w)
  exact ⟨⟨hf.toFinset, by rw [hf.coe_toFinset, Submodule.orthogonal_eq_bot_iff.mp hmax]⟩⟩

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.mass_trace_bound
#print axioms Kasumi.FreeBoundary.Medium.card_mul_mass_floor_le
#print axioms Kasumi.FreeBoundary.Medium.finite_of_mass_floor
