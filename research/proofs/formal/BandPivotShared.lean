import BandPivotRestore
import BandPivotPhysical
import BandPivotSwitch

/-! One common linear solve supplies all regular pivots, including
the scaled prescription, with identical restored residuals. -/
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
variable (hm : P.m z≠0) (h0 : P.m (load P.S b P.e c₀)=0)
    (hS : Function.Injective P.S) (hC : Function.Injective P.C)
    {j : W →ₗ[ℝ] ℝ} (ha : j (P.axis T)≠0) (hu : j (T w)≠0)

def Scheme.F (P : Scheme V) (z : V) (D : W →ₗ[ℝ] V) :=
  (project P.m z).comp D

def Scheme.G (P : Scheme V) (T : V →ₗ[ℝ] W) := T.comp P.M

def Scheme.scaledPressure (P : Scheme V) (D : W →ₗ[ℝ] V) (b : V) (c₀ : ℝ) (y : W) :=
  P.C (P.center D b c₀ y)+c₀•P.e

def Scheme.common (P : Scheme V) (D : W →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) (z : V)
    (j : W →ₗ[ℝ] ℝ) := compress j (P.axis T) (P.F z D) (P.G T)

def Scheme.sharedResidual (P : Scheme V) (D : W →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) (z : V)
    (j : W →ₗ[ℝ] ℝ) (b : V) (c₀ : ℝ) (y : W) :=
  let J := project j (P.axis T)
  J (J (P.centerRhs D T b c₀)-P.common D T z j y)

include hb he hr hα hm in
theorem scaled_pair (D : W →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) :
    P.scaled D T=pair (P.F z D) (P.G T) := as_pair hb he hα hm hr

include hs hb he hr hα hm hS hC in
theorem pair_injective :
    Function.Injective (pair (P.F z D) (P.G T)) := by
  rw [←scaled_pair hb he hr hα hm]
  apply nonsingular hs (law P) hb he hα
  intro v _ hv
  exact hC (hS (hv.trans (map_zero _).symm) |>.trans (map_zero _).symm)

include hs hb he hr hl hw hα hm in
theorem pair_direction :
    pair (P.F z D) (P.G T) (T w)=P.axis T := by
  rw [←scaled_pair hb he hr hα hm,common_axis hs hb hr hl hw hα]

include hs hb he hr hl hw hα hm hS hC ha hu in
theorem common_injective :
    Function.Injective (P.common D T z j) :=
  compress_injective (pair_injective hs hb he hr hα hm hS hC)
    (pair_direction hs hb he hr hl hw hα hm) ha hu

include hs hb he hα h0 in
theorem scaled_error (y : W) :
    P.S (P.scaledPressure D b c₀ y)-b=P.F z D (P.centerRhs D T b c₀-P.scaled D T y) := by
  have hf : P.centerRhs D T b c₀=T (P.M (load P.S b P.e c₀)) := by
    rw [Scheme.centerRhs,Scheme.center,state,map_zero,sub_zero]
  rw [hf]
  exact every_step hs (law P) (lift_base hb he P.eta) (centered hα P.H) h0 y

include hs hb he hr hl hw hα hm ha in
theorem shared_scaled (b : V) (c₀ : ℝ) (y : W) :
    let s := P.centerRhs D T b c₀
    let R := P.scaled D T
    s-R (restore j (P.axis T) (T w) R s 1 y) = P.sharedResidual D T z j b c₀ y := by
  rw [scaled_pair hb he hr hα hm]
  exact restore_scaled ha (pair_direction hs hb he hr hl hw hα hm) _ _

include hs hb he hr hl hw hd hα hm h0 ha in
theorem shared_pivot (hk : β+l w≠0) (y : W) :
    let s := P.rhs D T β b
    let R := P.R D T β
    s-R (restore j (P.axis T) (T w) R s (P.theta β (l w)) y) =
      P.sharedResidual D T z j b c₀ y := by
  have hrank (x : W) : P.R D T β x =
      pair (P.F z D) (P.G T) x+(P.g D x/P.pivot β)•P.axis T := by
    rw [←scaled_pair hb he hr hα hm,rank_one hd hα]
  have hu' := restore_shift (theta_ne hd hα hk) (axis_image hs hb hr hl hw hd hα)
    ha (fun x => P.g D x/P.pivot β) (P.dc D β b 0-c₀) (P.centerRhs D T b c₀) hrank y
  rw [←eq_sub_of_add_eq (moved_rhs hs hb hr hl hw hd hα h0).symm] at hu'
  exact hu'

end Kasumi.BandPivot
#print axioms Kasumi.BandPivot.scaled_pair
#print axioms Kasumi.BandPivot.pair_injective
#print axioms Kasumi.BandPivot.pair_direction
#print axioms Kasumi.BandPivot.common_injective
#print axioms Kasumi.BandPivot.scaled_error
#print axioms Kasumi.BandPivot.shared_scaled
#print axioms Kasumi.BandPivot.shared_pivot
