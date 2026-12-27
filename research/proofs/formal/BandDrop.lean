import BandGrade

/-! Exactly when can the physical solution be determined earlier?
The nullity restricted to one cyclic space records the discrepancy. -/
noncomputable section
namespace Kasumi.BandGauge
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {m l : V →ₗ[ℝ] ℝ} {e z : V} {A K H : V →ₗ[ℝ] V}
variable {S C L : V →ₗ[ℝ] V} {D : W →ₗ[ℝ] V} {T : V →ₗ[ℝ] W}
variable {η : V →ₗ[ℝ] ℝ} {σ : ℝ}
open Module FullKrylov
variable {F : W →ₗ[ℝ] V} {G : V →ₗ[ℝ] W} {R : W →ₗ[ℝ] W} {B : V →ₗ[ℝ] V}
variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ V]

theorem image_cyclic (h : F.comp R=B.comp F) (r : W) :
    (cyclic R r).map F = cyclic B (F r) := by
  rw [←stable_space R r (grade R r) le_rfl,maps_space h,stable_space _ _ _ (projected_le h r)]

theorem gap_formula (h : F.comp R=B.comp F) (r : W) :
    grade B (F r) + finrank ℝ (LinearMap.ker (F.domRestrict (cyclic R r))) =
      grade R r := by
  have hx := LinearMap.finrank_range_add_finrank_ker (F.domRestrict (cyclic R r))
  rw [LinearMap.range_domRestrict,image_cyclic h] at hx
  exact hx

theorem no_drop (h : F.comp R=B.comp F) (r : W) :
    grade R r=grade B (F r) ↔ cyclic R r ⊓ LinearMap.ker F = ⊥ := by
  rw [← LinearMap.injective_domRestrict_iff,←LinearMap.ker_eq_bot,←Submodule.finrank_eq_zero]
  have hf := gap_formula h r
  omega

theorem drop_iff (hi : Function.Injective (pair F G)) (r : W) :
    grade (pair F G) r = grade (pair G F) (F r) + 1 ↔
      cyclic (pair F G) r ⊓ LinearMap.ker F ≠ ⊥ := by
  rw [Ne,←no_drop (swap_map F G)]
  have h := grade_cost hi r
  omega

end Kasumi.BandGauge
#print axioms Kasumi.BandGauge.image_cyclic
#print axioms Kasumi.BandGauge.gap_formula
#print axioms Kasumi.BandGauge.no_drop
#print axioms Kasumi.BandGauge.drop_iff
