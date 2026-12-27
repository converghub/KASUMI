import BandImage

/-! The loss of information in stopping on the physical equation
costs at most one additional interface Krylov vector. -/
noncomputable section
namespace Kasumi.BandGauge
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {m l : V →ₗ[ℝ] ℝ} {e z : V} {A K H : V →ₗ[ℝ] V}
variable {S C L : V →ₗ[ℝ] V} {D : W →ₗ[ℝ] V} {T : V →ₗ[ℝ] W}
variable {η : V →ₗ[ℝ] ℝ} {σ : ℝ}
open Module FullKrylov
variable {F : W →ₗ[ℝ] V} {G : V →ₗ[ℝ] W} {R : W →ₗ[ℝ] W} {B : V →ₗ[ℝ] V}
variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ V]

theorem projected_le (h : F.comp R=B.comp F) (r : W) :
    grade B (F r) ≤ grade R r := by
  apply (grade_iff _ _ _).mpr
  rw [←maps_space h,←maps_space h,(grade_iff R r _).mp le_rfl]

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] in
theorem last_correction {r d : W} {n : ℕ} (hd : d ∈ space (pair F G) r n)
    (he : F (r-pair F G d)=0) :
    ∃ x∈space (pair F G) r (n+1), pair F G x=r := by
  refine ⟨_,Submodule.add_mem _ (growing _ _ _ hd) ?_,one_more he⟩
  simpa only [map_zero,sub_zero,zero_add] using
    (next_residual (pair F G) r 0 d n (by simpa only [map_zero,sub_zero] using hd))

theorem grade_cost (hi : Function.Injective (pair F G)) (r : W) :
    grade (pair G F) (F r) ≤ grade (pair F G) r ∧
    grade (pair F G) r ≤ grade (pair G F) (F r) + 1 := by
  refine ⟨projected_le (swap_map F G) r,?_⟩
  obtain ⟨d,hd,he⟩ := (image_exact hi r _).mpr le_rfl
  exact ((correction_iff _ _ _).mp (last_correction hd he)).1

theorem at_grade (hi : Function.Injective (pair F G)) (r : W) :
    let k := grade (pair G F) (F r)
    grade (pair F G) r = k ∨ grade (pair F G) r = k+1 := by
  obtain ⟨h,h'⟩ := grade_cost hi r
  dsimp
  omega

end Kasumi.BandGauge
#print axioms Kasumi.BandGauge.projected_le
#print axioms Kasumi.BandGauge.last_correction
#print axioms Kasumi.BandGauge.grade_cost
#print axioms Kasumi.BandGauge.at_grade
