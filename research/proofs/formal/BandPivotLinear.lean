import BandPivotCorrection

/-! The homogeneous operator and the actual affine right-hand side. -/
noncomputable section
namespace Kasumi.BandPivot
open BandGauge
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {A : V →ₗ[ℝ] V} {D : W →ₗ[ℝ] V} {T : V →ₗ[ℝ] W}
variable {l : V →ₗ[ℝ] ℝ} {z w b : V} {β c c₀ : ℝ}
variable {P : Scheme V}

def Scheme.K (P : Scheme V) (β : ℝ) : V →ₗ[ℝ] V :=
  P.H + ((P.pivot β)⁻¹ • P.eta.comp P.H).smulRight (P.aux β)

def Scheme.R (P : Scheme V) (D : W →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) (β : ℝ) :=
  schur (P.K β) D T

def Scheme.rhs (P : Scheme V) (D : W →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) (β : ℝ) (b : V) :=
  T (P.q D β b 0)

def Scheme.M (P : Scheme V) := lift P.H P.eta P.e

def Scheme.scaled (P : Scheme V) (D : W →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) :=
  schur P.M D T

def Scheme.g (P : Scheme V) (D : W →ₗ[ℝ] V) := P.eta.comp (P.H.comp D)

theorem apply_K (P : Scheme V) (β : ℝ) (v : V) :
    P.K β v=P.H v+(P.eta (P.H v)/P.pivot β)•P.aux β := by
  simp only [Scheme.K,LinearMap.add_apply,LinearMap.smulRight_apply,
    LinearMap.smul_apply,smul_eq_mul,LinearMap.comp_apply,div_eq_inv_mul]

theorem entry (P : Scheme V) (D : W →ₗ[ℝ] V) (b : V) (β : ℝ) (y : W) :
    P.dc D β b y=P.dc D β b 0+P.g D y/P.pivot β := by
  simp only [Scheme.dc,Scheme.offset,state,map_zero,sub_zero,map_sub,Scheme.g,
    LinearMap.comp_apply]
  ring

theorem affine_q (P : Scheme V) (D : W →ₗ[ℝ] V) (b : V) (β : ℝ) (y : W) :
    P.q D β b y = P.q D β b 0 - P.K β (D y) := by
  change state P.H D b y-P.dc D β b y•P.aux β =
    state P.H D b 0-P.dc D β b 0•P.aux β - P.K β (D y)
  rw [entry,add_smul,apply_K]
  simp only [state,Scheme.g,LinearMap.comp_apply,map_zero,sub_zero,map_sub]
  abel

theorem affine (P : Scheme V) (D : W →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) (β : ℝ) (b : V) (y : W) :
    T (P.q D β b y) - y = P.rhs D T β b - P.R D T β y := by
  rw [affine_q,map_sub]
  simp only [Scheme.rhs,Scheme.R,schur,LinearMap.add_apply,LinearMap.id_apply,LinearMap.comp_apply]
  abel

theorem zero_rhs (P : Scheme V) (D : W →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) (β : ℝ) :
    P.rhs D T β 0=0 := by
  simp [Scheme.rhs,Scheme.q,Scheme.adjust,Scheme.offset,state]

end Kasumi.BandPivot
#print axioms Kasumi.BandPivot.apply_K
#print axioms Kasumi.BandPivot.entry
#print axioms Kasumi.BandPivot.affine_q
#print axioms Kasumi.BandPivot.affine
#print axioms Kasumi.BandPivot.zero_rhs
