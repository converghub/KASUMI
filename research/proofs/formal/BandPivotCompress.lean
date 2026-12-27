import BandPivotObserve

/-! A square extension of the compressed map, factored on both sides.
The extension lets the physical solve start at any interface iterate. -/
noncomputable section
namespace Kasumi.BandPivot
open BandGauge
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
open Module FullKrylov
variable {F : W →ₗ[ℝ] V} {G : V →ₗ[ℝ] W} {j : W →ₗ[ℝ] ℝ} {f : V →ₗ[ℝ] ℝ}
variable {a u : W} {R : W →ₗ[ℝ] W}

def compress (j : W →ₗ[ℝ] ℝ) (a : W) (F : W →ₗ[ℝ] V) (G : V →ₗ[ℝ] W) :=
  pair (F.comp (project j a)) ((project j a).comp G)

theorem compress_row (ha : j a≠0) (F : W →ₗ[ℝ] V) (G : V →ₗ[ℝ] W) (y : W) :
    j (compress j a F G y)=j y := by
  rw [compress,expand,map_add,LinearMap.comp_apply,balanced ha,add_zero]

theorem compress_at (a : W) (F : W →ₗ[ℝ] V) (G : V →ₗ[ℝ] W) {y : W} (hy : j y=0) :
    compress j a F G y=project j a (pair F G y) := by
  rw [compress,expand,expand,LinearMap.comp_apply,LinearMap.comp_apply,
    map_add,unchanged hy]

theorem compress_project (ha : j a≠0) (F : W →ₗ[ℝ] V) (G : V →ₗ[ℝ] W) (y : W) :
    project j a (compress j a F G y)=project j a (pair F G (project j a y)) := by
  rw [compress,expand,expand,LinearMap.comp_apply,LinearMap.comp_apply,
    map_add,idempotent ha,map_add,idempotent ha]

theorem compress_injective (hi : Function.Injective (pair F G)) (h : pair F G u=a)
    (ha : j a≠0) (hu : j u≠0) : Function.Injective (compress j a F G) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro y hy
  have hj : j y=0 := by rw [←compress_row ha F G y,hy,map_zero]
  rw [compress_at a F G hj] at hy
  obtain ⟨t,ht⟩ : ∃ t : ℝ, y=t•u :=
    ⟨_,hi (by rw [map_smul,h]; exact sub_eq_zero.mp hy)⟩
  rw [ht,map_smul,smul_eq_mul] at hj
  rw [ht,(mul_eq_zero.mp hj).resolve_right hu,zero_smul]

theorem compress_residual (ha : j a≠0) (F : W →ₗ[ℝ] V) (G : V →ₗ[ℝ] W) (s y : W) :
    project j a (project j a s-compress j a F G y)=
      project j a (s-pair F G (project j a y)) := by
  rw [map_sub,idempotent ha,compress_project ha,map_sub]

theorem compress_bound [FiniteDimensional ℝ W] (ha : j a≠0) (F : W →ₗ[ℝ] V)
    (G : V →ₗ[ℝ] W) (s : W) {y : W} (hy : j y=0) :
    grade (compress j a F G) (project j a s-compress j a F G y)+1≤finrank ℝ W := by
  rw [←section_dimension ha]
  apply Nat.add_le_add_right
  apply grade_le
  · intro x hx
    rw [LinearMap.mem_ker,compress_row ha]
    exact hx
  rw [LinearMap.mem_ker,map_sub,balanced ha,compress_row ha,hy,sub_self]

theorem compress_observed_bound [FiniteDimensional ℝ V] (ha : f (F a)≠0) (G : V →ₗ[ℝ] W)
    (r : W) : let J := project (f.comp F) a
    grade (pair (J.comp G) (F.comp J)) ((F.comp J) r)+1 ≤ finrank ℝ (LinearMap.range F) := by
  rw [←observed_dimension ha]
  exact Nat.add_le_add_right (image_rank _ _ _) _

end Kasumi.BandPivot
#print axioms Kasumi.BandPivot.compress_row
#print axioms Kasumi.BandPivot.compress_at
#print axioms Kasumi.BandPivot.compress_project
#print axioms Kasumi.BandPivot.compress_injective
#print axioms Kasumi.BandPivot.compress_residual
#print axioms Kasumi.BandPivot.compress_bound
#print axioms Kasumi.BandPivot.compress_observed_bound
