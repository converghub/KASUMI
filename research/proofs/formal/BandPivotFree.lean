import BandPivotSwitch

/-! Alternative centering with any prescribed physical coefficient,
including zero. A balanced load is only needed to omit its scalar term. -/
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

def Scheme.freeState (P : Scheme V) (D : W →ₗ[ℝ] V) (b : V) (c₀ : ℝ) (x : W) :=
  P.center D b c₀ x + (P.m (load P.S b P.e c₀)/P.alpha)•P.e

theorem balance_specializes (h : P.m (load P.S b P.e c₀)=0)
    (D : W →ₗ[ℝ] V) (x : W) : P.freeState D b c₀ x=P.center D b c₀ x := by
  rw [Scheme.freeState,h,zero_div,zero_smul,add_zero]

theorem unbalanced_form (P : Scheme V) (D : W →ₗ[ℝ] V) (b : V) (c₀ : ℝ) (x : W) :
    let rhs := load P.S b P.e c₀
    let v := P.H (rhs-D x)
    P.freeState D b c₀ x=v+((P.m rhs-P.eta v)/P.alpha)•P.e := by
  dsimp only
  rw [Scheme.freeState,Scheme.center,state,Scheme.M,lift_eq,sub_div,Scheme.alpha]
  module

include hs hb hr hl hw hd hα in
theorem free_transport (b : V) (c₀ : ℝ) (y : W) :
    P.freeState D b c₀ (P.move D T w β b c₀ y) =
      P.q D β b y+(P.dc D β b y-c₀)•w := by
  have hc := corrected hd b D y
  rw [Scheme.equilibrium] at hc
  have ht : P.eta (P.q D β b y+(P.dc D β b y-c₀)•w)=P.m (load P.S b P.e c₀) := by
    rw [map_add,map_smul,total_w hw,smul_eq_mul,load,map_sub,map_smul,smul_eq_mul,←hc]
    change _=_-c₀*P.mass
    ring
  rw [Scheme.freeState,Scheme.center,state,Scheme.M]
  change project P.eta P.e (P.H _) + _ = _
  rw [moved_base hs hb hr hl hw,annihilate hα,←ht]
  exact (decompose P.eta P.e _).symm

include hs hb hr hl hw hd hα in
theorem free_recover (hk : β+l w≠0) (b : V) (c₀ : ℝ) (y : W) :
    let r := P.freeState D b c₀ (P.move D T w β b c₀ y)
    P.dc D β b y=(l r+l w*c₀)/(β+l w) := by
  dsimp only
  rw [free_transport hs hb hr hl hw hd hα,map_add,map_smul,pin_correction hl,smul_eq_mul,
    eq_div_iff hk]
  ring

include hs hb hr hl hw hd hα in
theorem free_equivalence (b : V) (c₀ : ℝ) (y : W) :
    let x := P.move D T w β b c₀ y
    let r := P.freeState D b c₀ x
    P.C r+c₀•P.e=P.pressure D β b y ∧ T r-x=T (P.q D β b y)-y := by
  dsimp only
  rw [free_transport hs hb hr hl hw hd hα,map_add,map_smul,hw,Scheme.pressure,Scheme.move,
    map_add,map_smul,add_sub_add_right_eq_sub]
  exact ⟨by module,rfl⟩

end Kasumi.BandPivot
#print axioms Kasumi.BandPivot.balance_specializes
#print axioms Kasumi.BandPivot.unbalanced_form
#print axioms Kasumi.BandPivot.free_transport
#print axioms Kasumi.BandPivot.free_recover
#print axioms Kasumi.BandPivot.free_equivalence
