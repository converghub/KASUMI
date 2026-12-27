import BandStopping

/-! One pressure prescription. The same Krylov space can be used with
either of two stopping objectives, including when storage vanishes. -/
noncomputable section
namespace Kasumi.BandGauge
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {m l : V →ₗ[ℝ] ℝ} {e z : V} {A K H : V →ₗ[ℝ] V}
variable {S C L : V →ₗ[ℝ] V} {D : W →ₗ[ℝ] V} {T : V →ₗ[ℝ] W}
variable {η : V →ₗ[ℝ] ℝ} {σ : ℝ}
open Module FullKrylov
variable {F : W →ₗ[ℝ] V} {G : V →ₗ[ℝ] W} {R : W →ₗ[ℝ] W} {B : V →ₗ[ℝ] V}
variable (hs : Split S C A D T) (ht : TotalLaw m S C σ η)
    (hb : Base A H m z) (hA : project m z (A e)=0)
    (hη : η e≠0) (hm : m z≠0)
    (hr : ∀ q, project m z (A q) = 0 → ∃ t : ℝ, q=t•e)
    (hu : ∀ v, η v=0 → S (C v)=0 → v=0)

include hs ht hb hA hη hu in
theorem nonsingular :
    Function.Injective (schur (lift H η e) D T) :=
  injective hs ht (lift_base hb hA η) (centered hη H) hu

include hb hA hη hm hr in
theorem as_pair :
    schur (lift H η e) D T = pair ((project m z).comp D) (T.comp (lift H η e)) :=
  paired (kills hr hη hm (lift_base hb hA η) (centered hη H)) _ _ _

variable [FiniteDimensional ℝ V]

include hs ht hb hA hη hm hr hu in
theorem physical {b : V} {c : ℝ} (h0 : m (load S b e c)=0)
    (y : W) (n : ℕ) (f : V → ℝ) (fz : f 0=0) (fp : ∀ x, x≠0 → 0 < f x) :
    let M := lift H η e
    let J := (project m z).comp D
    let R := schur M D T
    let s := T (M (load S b e c))
    ((∃ d, Minimizes R s y n (f ∘ J) d) ∧
      (∀ d, Minimizes R s y n (f ∘ J) d →
        S (C (state M D (load S b e c) (y+d))+c•e)=b)) ↔
          grade (pair (T.comp M) J) (J (s-R y)) ≤ n := by
  let M := lift H η e
  let J := (project m z).comp D
  let R := schur M D T
  let s := T (M (load S b e c))
  have hR : R=pair J (T.comp M) := as_pair hb hA hη hm hr
  have hi : Function.Injective (pair J (T.comp M)) := by
    rw [←hR]
    exact nonsingular hs ht hb hA hη hu
  have hq : J.comp R = (pair (T.comp M) J).comp J := by rw [hR,swap_map]
  have hh (d : W) : S (C (state M D (load S b e c) (y+d))+c•e)=b ↔ J (s-R (y+d))=0 := by
    rw [←sub_eq_zero]
    change residual S C b e c _ = 0 ↔ _
    rw [every_step hs ht (lift_base hb hA η) (centered hη H) h0]
    rfl
  have hx := first_step hq (other_injective hi) s y n f fz fp
  constructor
  · rintro ⟨hx₁,hx₂⟩
    exact hx.mp ⟨hx₁,fun d hd => (hh d).mp (hx₂ d hd)⟩
  intro hn
  obtain ⟨h₁,h₂⟩ := hx.mpr hn
  exact ⟨h₁,fun d hd => (hh d).mpr (h₂ d hd)⟩

end Kasumi.BandGauge
#print axioms Kasumi.BandGauge.nonsingular
#print axioms Kasumi.BandGauge.as_pair
#print axioms Kasumi.BandGauge.physical
