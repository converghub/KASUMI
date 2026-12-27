import BandPair
import FullKrylov

/-! Exact time to reach a zero residual in an observed space, allowing
a singular observation and arbitrary initial iterates. -/
noncomputable section
namespace Kasumi.BandGauge
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {m l : V →ₗ[ℝ] ℝ} {e z : V} {A K H : V →ₗ[ℝ] V}
variable {S C L : V →ₗ[ℝ] V} {D : W →ₗ[ℝ] V} {T : V →ₗ[ℝ] W}
variable {η : V →ₗ[ℝ] ℝ} {σ : ℝ}
open Module FullKrylov
variable {F : W →ₗ[ℝ] V} {G : V →ₗ[ℝ] W} {R : W →ₗ[ℝ] W} {B : V →ₗ[ℝ] V}

theorem maps_space (h : F.comp R=B.comp F) (r : W) (n : ℕ) :
    (space R r n).map F=space B (F r) n := by
  induction n with
  | zero => simp [space]
  | succ n ih =>
    rw [space,space,Submodule.map_sup,Submodule.map_span,Set.image_singleton,
      ← Submodule.map_comp,h,Submodule.map_comp,ih]

theorem maps_relative (h : F.comp R=B.comp F) (r d : W) :
    F (r-R d) = F r-B (F d) := by
  rw [map_sub]
  exact congrArg (F r-·) (LinearMap.congr_fun h d)

theorem all_images (h : F.comp R=B.comp F) (r : W) (n : ℕ) (v : V) :
    (∃ d∈space R r n, F (r-R d)=v) ↔ (∃ x∈space B (F r) n, F r-B x=v) := by
  rw [← maps_space h]
  constructor
  · rintro ⟨d,hd,rfl⟩
    exact ⟨F d,Submodule.mem_map_of_mem hd,(maps_relative h r d).symm⟩
  rintro ⟨_,⟨d,hd,rfl⟩,he⟩
  exact ⟨d,hd,(maps_relative h r d).trans he⟩

variable [FiniteDimensional ℝ V]

theorem image_steps (h : F.comp R=B.comp F) (hi : Function.Injective B) (r : W) (n : ℕ) :
    (∃ d∈space R r n, F (r-R d)=0) ↔ grade B (F r) ≤ n := by
  rw [all_images h]
  simp_rw [sub_eq_zero,eq_comm (a:=F r)]
  rw [correction_iff,and_iff_left hi.injOn]

theorem image_rank (F : W →ₗ[ℝ] V) (G : V →ₗ[ℝ] W) (r : W) :
    grade (pair G F) (F r) ≤ finrank ℝ (LinearMap.range F) := by
  refine grade_le _ _ _ ?_ ⟨r,rfl⟩
  rintro _ ⟨y,rfl⟩
  exact ⟨pair F G y,swap F G y⟩

theorem image_exact (hi : Function.Injective (pair F G)) (r : W) (n : ℕ) :
    (∃ d∈space (pair F G) r n, F (r-pair F G d)=0) ↔ grade (pair G F) (F r) ≤ n :=
  image_steps (swap_map F G) (other_injective hi) r n

end Kasumi.BandGauge
#print axioms Kasumi.BandGauge.maps_space
#print axioms Kasumi.BandGauge.maps_relative
#print axioms Kasumi.BandGauge.all_images
#print axioms Kasumi.BandGauge.image_steps
#print axioms Kasumi.BandGauge.image_rank
#print axioms Kasumi.BandGauge.image_exact
