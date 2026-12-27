import BandPivotScale

/-! Pointwise equivalence of different charts. A warm start can be
transported without changing pressure or the interface residual. -/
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
variable {y : W} (h0 : P.m (load P.S b P.e c₀)=0)

def Scheme.move (P : Scheme V) (D : W →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) (w : V)
    (β : ℝ) (b : V) (c₀ : ℝ) (y : W) := y+(P.dc D β b y-c₀)•T w

def Scheme.center (P : Scheme V) (D : W →ₗ[ℝ] V) (b : V) (c₀ : ℝ) (x : W) :=
  state P.M D (load P.S b P.e c₀) x

def Scheme.centerRhs (P : Scheme V) (D : W →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) (b : V) (c₀ : ℝ) :=
  T (P.center D b c₀ 0)

theorem centered_affine (P : Scheme V) (D : W →ₗ[ℝ] V) (T : V →ₗ[ℝ] W)
    (b : V) (c₀ : ℝ) (x : W) :
    T (P.center D b c₀ x)-x=P.centerRhs D T b c₀-P.scaled D T x := by
  change _=T (P.center D b c₀ 0)-(x+T (P.M (D x)))
  simp only [Scheme.center,state,map_sub,map_zero,sub_zero]
  abel

include hs hb hr hl hw in
theorem moved_base (b : V) (c₀ β : ℝ) (y : W) :
    P.H (load P.S b P.e c₀-D (P.move D T w β b c₀ y)) =
      P.q D β b y+(P.dc D β b y-c₀)•w -
        (β*P.dc D β b y+(P.dc D β b y-c₀)*l w)•P.e := by
  change _=P.H (b-D y)-P.dc D β b y•(P.h-β•P.e)+_ - _
  rw [Scheme.move,load,map_add D,map_smul,map_sub P.H,map_sub,map_smul,
    map_add,map_smul,pinned_direction hs hb hr hl hw,map_sub]
  change P.H b - c₀•P.h - _=_
  module

include h0 hw hd in
theorem moved_total (D : W →ₗ[ℝ] V) (y : W) :
    P.eta (P.q D β b y+(P.dc D β b y-c₀)•w)=0 := by
  have hc := corrected hd b D y
  rw [Scheme.equilibrium] at hc
  rw [load,map_sub,map_smul,smul_eq_mul] at h0
  change P.m b-c₀*P.mass=0 at h0
  rw [map_add,map_smul,total_w hw,smul_eq_mul]
  linarith only [hc,h0]

include hs hb hr hl hw hd hα h0 in
theorem moved_q (y : W) :
    P.center D b c₀ (P.move D T w β b c₀ y) =
      P.q D β b y+(P.dc D β b y-c₀)•w := by
  change project P.eta P.e (P.H _) = _
  rw [moved_base hs hb hr hl hw,annihilate hα,unchanged (moved_total hw hd h0 D y)]

include hs hb hr hl hw hd hα h0 in
theorem moved_pressure (y : W) :
    P.C (P.center D b c₀ (P.move D T w β b c₀ y))+c₀•P.e=P.pressure D β b y := by
  rw [moved_q hs hb hr hl hw hd hα h0,map_add,map_smul,hw,Scheme.pressure]
  module

include hs hb hr hl hw hd hα h0 in
theorem moved_residual (y : W) :
    P.centerRhs D T b c₀-P.scaled D T (P.move D T w β b c₀ y) =
      P.rhs D T β b-P.R D T β y := by
  rw [←centered_affine,←affine,moved_q hs hb hr hl hw hd hα h0,Scheme.move,
    map_add,map_smul,add_sub_add_right_eq_sub]

include hs hb hr hl hw hd hα h0 in
theorem moved_rhs :
    P.centerRhs D T b c₀=P.rhs D T β b+(P.dc D β b 0-c₀)•P.axis T := by
  have hx := moved_residual hs hb hr hl hw hd hα h0 0
  rw [Scheme.move,zero_add,map_smul,common_axis hs hb hr hl hw hα,map_zero,sub_zero] at hx
  exact sub_eq_iff_eq_add.mp hx

end Kasumi.BandPivot
#print axioms Kasumi.BandPivot.centered_affine
#print axioms Kasumi.BandPivot.moved_base
#print axioms Kasumi.BandPivot.moved_total
#print axioms Kasumi.BandPivot.moved_q
#print axioms Kasumi.BandPivot.moved_pressure
#print axioms Kasumi.BandPivot.moved_residual
#print axioms Kasumi.BandPivot.moved_rhs
