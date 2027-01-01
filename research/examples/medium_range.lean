import medium_physical

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable (L : Kernel H) (b : Body)

def ordinary : H →L[ℝ] H →L[ℝ] ℝ := massOp L b - hilbertPair

theorem ordinary_form (v w : H) :
    ordinary L b v w = massForm L b v w - ⟪v,w⟫ := by
  rw [ordinary,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,massOp_apply]
  rfl

theorem ordinary_integral (v w : H) :
    ordinary L b v w = ∫ x, (∑ i, displ L v x i * displ L w x i) ∂b.mass := by
  rw [ordinary_form,massForm,add_sub_cancel_left]

theorem ordinary_swap (v w : H) : ordinary L b v w = ordinary L b w v := by
  rw [ordinary_form,ordinary_form,mass_symm L b v w,real_inner_comm v w]

variable [CompleteSpace H]

/-- Pointwise existence for every force already implies a uniform mass
floor. Neither uniqueness nor a continuous choice of inverse is assumed. -/
theorem floor_of_all_loads (h : ∀ z : H, ∃ a : H, ∀ w : H, ordinary L b a w = ⟪z,w⟫) :
    ∃ c > (0:ℝ), ∀ v, c * ‖v‖^2 ≤ massForm L b v v - ⟪v,v⟫ := by
  let J := InnerProductSpace.toDual ℝ H
  have hs : Function.Surjective (ordinary L b) := by
    intro f
    obtain ⟨v,rfl⟩ := J.surjective f
    obtain ⟨a,ha⟩ := h v
    exact ⟨a,ContinuousLinearMap.ext fun w => ha w⟩
  obtain ⟨C,hC,hh⟩ := (ordinary L b).exists_preimage_norm_le hs
  refine ⟨1/C,one_div_pos.mpr hC,fun v => ?_⟩
  obtain ⟨a,ha,hb⟩ := hh (J v)
  rw [J.norm_map] at hb
  have hvs (w : H) : ordinary L b a w = ⟪v,w⟫ := by rw [ha]; rfl
  have hq : ⟪v,a⟫ ≤ C*‖v‖^2 :=
    (real_inner_le_norm v a).trans ((mul_le_mul_of_nonneg_left hb (norm_nonneg v)).trans_eq
      (by ring))
  have hn (w : H) : 0 ≤ ordinary L b w w := by
    rw [ordinary_form,real_inner_self_eq_norm_sq]
    exact sub_nonneg.mpr (mass_lower L b w)
  have he := hn (C • v - a)
  rw [map_sub (ordinary L b),map_smul (ordinary L b),ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,map_sub,map_smul,map_sub,map_smul,ordinary_swap L b v a,
    hvs,hvs,real_inner_self_eq_norm_sq,smul_eq_mul,smul_eq_mul,smul_eq_mul] at he
  rw [← ordinary_form,one_div,inv_mul_le_iff₀ hC]
  apply le_of_mul_le_mul_left _ hC
  linarith only [he,hq]

theorem all_loads_iff :
    (∀ z : H, ∃ a : H, ∀ w : H, ordinary L b a w = ⟪z,w⟫) ↔
      FiniteDimensional ℝ H ∧ Visible L b := by
  constructor
  · intro h
    obtain ⟨c,hc,hv⟩ := floor_of_all_loads L b h
    exact ⟨finite_of_mass_floor L b hc hv, visible_of_mass_floor L b hc hv⟩
  · rintro ⟨_,hv⟩ z
    exact ⟨solveMass (physical hv) z,fun w => by
      rw [ordinary_integral,← physical_mass hv,solve_work]⟩

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.ordinary_form
#print axioms Kasumi.FreeBoundary.Medium.ordinary_integral
#print axioms Kasumi.FreeBoundary.Medium.ordinary_swap
#print axioms Kasumi.FreeBoundary.Medium.floor_of_all_loads
#print axioms Kasumi.FreeBoundary.Medium.all_loads_iff
