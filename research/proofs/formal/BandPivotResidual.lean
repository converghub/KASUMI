import BandPivotCorrection

/-! No convergence is assumed. The physical residual is observable
at every iterate, even if D has dependent columns. -/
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

include hb he in
theorem aux_projection (β : ℝ) :
    project P.m z (A (P.aux β)) = project P.m z P.chi := by
  rw [Scheme.aux,Scheme.h,map_sub A,map_smul,map_sub,map_smul,he,smul_zero,sub_zero,hb]

include hb he in
theorem base_projection (D : W →ₗ[ℝ] V) (b : V) (c β : ℝ) (y : W) :
    project P.m z (A (state P.H D b y-c•P.aux β) - (load P.S b P.e c-D y))=0 := by
  rw [state,map_sub (project ..),map_sub A,map_smul,map_sub,map_smul,
    aux_projection hb he,hb,load]
  simp only [Scheme.chi,map_sub,map_smul]
  abel

include hs hb he hd in
theorem residual_at (b : V) (y : W) :
    P.S (P.pressure D β b y)-b = project P.m z (D (T (P.q D β b y)-y)) := by
  let c := P.dc D β b y
  let q := P.q D β b y
  have ht : P.m (residual P.S P.C b P.e c q)=0 := by
    rw [total_residual]
    exact sub_eq_zero.mpr (corrected hd b D y)
  have hv : project P.m z (A q - (load P.S b P.e c-D y))=0 :=
    base_projection hb he D b c β y
  change residual P.S P.C b P.e c q = _
  rw [ledger hs b P.e z P.m c q y,hv,ht,zero_div,zero_smul,zero_add,add_zero]

include hs hb he hd in
theorem exact_criterion (b : V) (y : W) :
    P.S (P.pressure D β b y)=b ↔ project P.m z (D (T (P.q D β b y)-y))=0 := by
  rw [←sub_eq_zero,residual_at hs hb he hd]

include hs hb he hd in
theorem solve_reduced {y : W} (hy : T (P.q D β b y)=y) :
    P.S (P.pressure D β b y)=b := by
  rw [exact_criterion hs hb he hd,hy,sub_self,map_zero,map_zero]

end Kasumi.BandPivot
#print axioms Kasumi.BandPivot.aux_projection
#print axioms Kasumi.BandPivot.base_projection
#print axioms Kasumi.BandPivot.residual_at
#print axioms Kasumi.BandPivot.exact_criterion
#print axioms Kasumi.BandPivot.solve_reduced
