import BandPivotCompress

/-! Restore the missing direction after each compressed step. Neither
a linear solve nor the inverse of the interface matrix is required. -/
noncomputable section
namespace Kasumi.BandPivot
open BandGauge
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
open Module FullKrylov
variable {F : W →ₗ[ℝ] V} {G : V →ₗ[ℝ] W} {j : W →ₗ[ℝ] ℝ} {f : V →ₗ[ℝ] ℝ}
variable {a u : W} {R : W →ₗ[ℝ] W}

def restore (j : W →ₗ[ℝ] ℝ) (a u : W) (R : W →ₗ[ℝ] W) (s : W) (θ : ℝ) (y : W) :=
  project j a y + ((j (s-R (project j a y))/j a)/θ)•u

theorem restore_residual {θ : ℝ} (hθ : θ≠0) (hr : R u=θ•a) (j : W →ₗ[ℝ] ℝ) (s y : W) :
    s-R (restore j a u R s θ y) = project j a (s-R (project j a y)) := by
  rw [restore,map_add,map_smul,hr,smul_smul,div_mul_cancel₀ _ hθ,←sub_sub]
  rfl

theorem restore_shift {θ : ℝ} (hθ : θ≠0) (hr : R u=θ•a) (ha : j a≠0)
    (p : W → ℝ) (c : ℝ) (s : W) (hrank : ∀ x, R x=pair F G x+p x•a) (y : W) :
    (s-c•a)-R (restore j a u R (s-c•a) θ y) =
      project j a (project j a s-compress j a F G y) := by
  rw [restore_residual hθ hr,compress_residual ha,hrank,map_sub,
    annihilate ha,map_add,map_smul,project_zero ha,smul_zero,add_zero,map_sub]

theorem restore_scaled (ha : j a≠0) (hr : pair F G u=a) (s y : W) :
    s-pair F G (restore j a u (pair F G) s 1 y) =
      project j a (project j a s-compress j a F G y) := by
  rw [restore_residual one_ne_zero (show pair F G u=(1:ℝ)•a by rw [hr,one_smul]),
    compress_residual ha]

theorem restore_minimum [FiniteDimensional ℝ V]
    (hi : Function.Injective (pair F G)) (hr : pair F G u=a) (ha : f (F a)≠0)
    (hu : f (F u)≠0) (s y : W) (n : ℕ) (h : V → ℝ) (hz : h 0=0) (hp : ∀ v, v≠0 → 0<h v) :
    let J := project (f.comp F) a
    let L := compress (f.comp F) a F G
    ((∃ d, Minimizes L (J s) y n (h ∘ (F.comp J)) d) ∧
      (∀ d, Minimizes L (J s) y n (h ∘ (F.comp J)) d →
        F (s-pair F G (restore (f.comp F) a u (pair F G) s 1 (y+d)))=0)) ↔
      grade (pair (J.comp G) (F.comp J)) ((F.comp J) (J s-L y)) ≤ n := by
  have hj : (f.comp F) a≠0 := ha
  have hc := compress_injective hi hr hj hu
  dsimp only
  simp_rw [restore_scaled hj hr]
  exact first_step (swap_map _ _) (other_injective hc) _ _ _ _ hz hp

end Kasumi.BandPivot
#print axioms Kasumi.BandPivot.restore_residual
#print axioms Kasumi.BandPivot.restore_shift
#print axioms Kasumi.BandPivot.restore_scaled
#print axioms Kasumi.BandPivot.restore_minimum
