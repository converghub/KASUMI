import BandDrop

/-! The measured objective may only be a seminorm on the search space.
No nonzero interface residual is ruled out a priori. -/
noncomputable section
namespace Kasumi.BandGauge
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {m l : V →ₗ[ℝ] ℝ} {e z : V} {A K H : V →ₗ[ℝ] V}
variable {S C L : V →ₗ[ℝ] V} {D : W →ₗ[ℝ] V} {T : V →ₗ[ℝ] W}
variable {η : V →ₗ[ℝ] ℝ} {σ : ℝ}
open Module FullKrylov
variable {F : W →ₗ[ℝ] V} {G : V →ₗ[ℝ] W} {R : W →ₗ[ℝ] W} {B : V →ₗ[ℝ] V}

theorem observed (F : W →ₗ[ℝ] V) (R : W →ₗ[ℝ] W) (s y : W) (n : ℕ)
    (f : V → ℝ) (fz : f 0=0) (fp : ∀ x, x≠0 → 0 < f x)
    (he : ∃ d∈space R (s-R y) n, F (s-R (y+d))=0) :
    (∃ d, Minimizes R s y n (f ∘ F) d) ∧
      (∀ d, Minimizes R s y n (f ∘ F) d → F (s-R (y+d))=0) := by
  obtain ⟨u,hu,hs⟩ := he
  constructor
  · refine ⟨u,hu,fun d _ => ?_⟩
    simp only [Function.comp_apply,hs,fz]
    by_cases hd : F (s-R (y+d))=0
    · rw [hd,fz]
    exact (fp _ hd).le
  intro d hd
  have hm := hd.2 u hu
  simp only [Function.comp_apply,hs,fz] at hm
  exact Classical.byContradiction fun h => (not_lt.mpr hm) (fp _ h)

variable [FiniteDimensional ℝ V]

theorem first_step (h : F.comp R=B.comp F) (hi : Function.Injective B) (s y : W) (n : ℕ)
    (f : V → ℝ) (fz : f 0=0) (fp : ∀ x, x≠0 → 0 < f x) :
    ((∃ d, Minimizes R s y n (f ∘ F) d) ∧
      (∀ d, Minimizes R s y n (f ∘ F) d → F (s-R (y+d))=0)) ↔
        grade B (F (s-R y)) ≤ n := by
  rw [←image_steps h hi]
  simp_rw [sub_sub,← map_add]
  refine ⟨?_,observed F R s y n f fz fp⟩
  rintro ⟨⟨d,hd⟩,he⟩
  exact ⟨d,hd.1,he d hd⟩

theorem at_rank (hi : Function.Injective (pair F G)) (s y : W) (n : ℕ)
    (hn : finrank ℝ (LinearMap.range F) ≤ n)
    (f : V → ℝ) (fz : f 0=0) (fp : ∀ x, x≠0 → 0 < f x) :
    (∃ d, Minimizes (pair F G) s y n (f ∘ F) d) ∧
      (∀ d, Minimizes (pair F G) s y n (f ∘ F) d → F (s-pair F G (y+d))=0) :=
  (first_step (swap_map F G) (other_injective hi) s y n f fz fp).mpr
    ((image_rank F G _).trans hn)

end Kasumi.BandGauge
#print axioms Kasumi.BandGauge.observed
#print axioms Kasumi.BandGauge.first_step
#print axioms Kasumi.BandGauge.at_rank
