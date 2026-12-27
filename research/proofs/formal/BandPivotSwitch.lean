import BandPivotMove

/-! Closed-form changes of interface coordinates, including finite
pivots on either side. The displacement is computed from cached data. -/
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
variable (hk : β+l w≠0) (h0 : P.m (load P.S b P.e c₀)=0)

def Scheme.undo (P : Scheme V) (D : W →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) (w : V)
    (β k : ℝ) (b : V) (c₀ : ℝ) (x : W) :=
  x-((P.dc D β b x-c₀)/P.theta β k)•T w

def Scheme.switchAt (P : Scheme V) (D : W →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) (w : V)
    (β β' k : ℝ) (b : V) (c₀ : ℝ) (y : W) :=
  P.undo D T w β' k b c₀ (P.move D T w β b c₀ y)

include hd hα in
theorem theta_ne {k : ℝ} (h : β+k≠0) : P.theta β k ≠ 0 :=
  div_ne_zero (mul_ne_zero hα h) hd

include hs hb hr hl hw hd in
theorem slide (b : V) (y : W) (t : ℝ) :
    P.dc D β b (y+t•T w)=P.dc D β b y+t*(P.theta β (l w)-1) := by
  rw [entry,entry P D b β y,map_add,map_smul,smul_eq_mul,←ratio hs hb hr hl hw hd]
  ring

include hs hb hr hl hw hd hα hk in
theorem undo_move (b : V) (c₀ : ℝ) :
    Function.LeftInverse (P.undo D T w β (l w) b c₀) (P.move D T w β b c₀) := by
  intro y
  have ht := theta_ne hd hα hk
  rw [Scheme.undo,Scheme.move,slide hs hb hr hl hw hd]
  have hv (c : ℝ) : (c+(c-c₀)*(P.theta β (l w)-1)-c₀)/P.theta β (l w)=c-c₀ := by
    rw [div_eq_iff ht]
    ring
  rw [hv,add_sub_cancel_right]

include hs hb hr hl hw hd hα hk in
theorem move_undo (b : V) (c₀ : ℝ) :
    Function.RightInverse (P.undo D T w β (l w) b c₀) (P.move D T w β b c₀) := by
  intro x
  have ht := theta_ne hd hα hk
  rw [Scheme.move,Scheme.undo,sub_eq_add_neg x,←neg_smul,slide hs hb hr hl hw hd]
  have hv (c : ℝ) : c+(-((c-c₀)/P.theta β (l w)))*(P.theta β (l w)-1)-c₀ =
      (c-c₀)/P.theta β (l w) := by
    field_simp
    ring
  rw [hv,neg_smul,←sub_eq_add_neg,sub_add_cancel]

include hs hb hr hl hw hd hα h0 in
theorem switch_exact {β' : ℝ} (hd' : P.pivot β'≠0) (hk' : β'+l w≠0) (y : W) :
    let x := P.switchAt D T w β β' (l w) b c₀ y
    P.pressure D β' b x=P.pressure D β b y ∧
      P.rhs D T β' b-P.R D T β' x=P.rhs D T β b-P.R D T β y := by
  dsimp only [Scheme.switchAt]
  rw [←moved_pressure hs hb hr hl hw hd' hα h0,
    ←moved_residual hs hb hr hl hw hd' hα h0,move_undo hs hb hr hl hw hd' hα hk' b c₀ _]
  exact ⟨moved_pressure hs hb hr hl hw hd hα h0 y,moved_residual hs hb hr hl hw hd hα h0 y⟩

end Kasumi.BandPivot
#print axioms Kasumi.BandPivot.theta_ne
#print axioms Kasumi.BandPivot.slide
#print axioms Kasumi.BandPivot.undo_move
#print axioms Kasumi.BandPivot.move_undo
#print axioms Kasumi.BandPivot.switch_exact
