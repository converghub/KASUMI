import BandPivotRegular

/-! The first successful physical Krylov objective applies unchanged
to every regular scalar pivot. No positivity on ker (P D) is needed. -/
noncomputable section
namespace Kasumi.BandPivot
open BandGauge
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {A : V →ₗ[ℝ] V} {D : W →ₗ[ℝ] V} {T : V →ₗ[ℝ] W}
variable {l : V →ₗ[ℝ] ℝ} {z w b : V} {β c c₀ : ℝ}
variable {P : Scheme V}
variable (hs : Split P.S P.C A D T) (hb : Base A P.H P.m z) (he : project P.m z (A P.e)=0)
    (hr : ∀ v, project P.m z (A v)=0 → ∃ t : ℝ, v=t•P.e)
    (hl : P.pinnedAt l) (hw : P.C w=P.e) (hd : P.pivot β≠0)
    (hα : P.alpha≠0)
open Module FullKrylov

include hb hr hl in
theorem K_kills (hm : P.m z≠0) (β : ℝ) : P.K β z=0 := by
  have hz : P.H z=0 := kills hr (by rw [hl.1]; norm_num : l P.e≠0) hm hb hl.2
  rw [apply_K,hz,map_zero,zero_div,zero_smul,add_zero]

include hb hr hl in
theorem pivot_pair (hm : P.m z≠0) (β : ℝ) (D : W →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) :
    P.R D T β = pair ((project P.m z).comp D) (T.comp (P.K β)) :=
  paired (K_kills hb hr hl hm β) _ _ _

include hs hb he hd in
theorem criterion (b : V) (y : W) :
    P.S (P.pressure D β b y)=b ↔
      ((project P.m z).comp D) (P.rhs D T β b-P.R D T β y)=0 := by
  rw [exact_criterion hs hb he hd,affine]
  rfl

include hs hb he hr hl hw hd in
theorem pivot_physical [FiniteDimensional ℝ V] (hS : Function.Injective P.S)
    (hC : Function.Injective P.C) (hk : β+l w≠0) (hm : P.m z≠0)
    (b : V) (y : W) (n : ℕ) (f : V → ℝ) (fz : f 0=0) (fp : ∀ x, x≠0 → 0 < f x) :
    let F := (project P.m z).comp D
    let G := T.comp (P.K β)
    let R := P.R D T β
    let s := P.rhs D T β b
    ((∃ d, Minimizes R s y n (f ∘ F) d) ∧
      (∀ d, Minimizes R s y n (f ∘ F) d →
        P.S (P.pressure D β b (y+d))=b)) ↔ grade (pair G F) (F (s-R y)) ≤ n := by
  let F := (project P.m z).comp D
  let G := T.comp (P.K β)
  have hR : P.R D T β = pair F G := pivot_pair hb hr hl hm β D T
  have hi : Function.Injective (pair F G) := by
    rw [←hR]
    exact regular hs hb he hl hw hd hS hC hk
  have hq : F.comp (P.R D T β) = (pair G F).comp F := by rw [hR,swap_map]
  dsimp only
  simp_rw [criterion hs hb he hd]
  exact first_step hq (other_injective hi) _ y n f fz fp

end Kasumi.BandPivot
#print axioms Kasumi.BandPivot.K_kills
#print axioms Kasumi.BandPivot.pivot_pair
#print axioms Kasumi.BandPivot.criterion
#print axioms Kasumi.BandPivot.pivot_physical
