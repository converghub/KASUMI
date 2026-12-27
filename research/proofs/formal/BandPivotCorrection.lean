import BandPivotScheme

/-! Separate the correction on the constant from the variable response.
This keeps the signs of the two right-hand sides explicit. -/
noncomputable section
namespace Kasumi.BandPivot
open BandGauge
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {A : V →ₗ[ℝ] V} {D : W →ₗ[ℝ] V} {T : V →ₗ[ℝ] W}
variable {l : V →ₗ[ℝ] ℝ} {z w b : V} {β c c₀ : ℝ}
variable {P : Scheme V}

def Scheme.offset (P : Scheme V) (β : ℝ) (b v : V) :=
  (P.m b-P.eta v)/P.pivot β

def Scheme.adjust (P : Scheme V) (β : ℝ) (b v : V) :=
  v - P.offset β b v • P.aux β

def Scheme.q (P : Scheme V) (D : W →ₗ[ℝ] V) (β : ℝ) (b : V) (y : W) :=
  P.adjust β b (state P.H D b y)

def Scheme.dc (P : Scheme V) (D : W →ₗ[ℝ] V) (β : ℝ) (b : V) (y : W) :=
  P.offset β b (state P.H D b y)

def Scheme.pressure (P : Scheme V) (D : W →ₗ[ℝ] V) (β : ℝ) (b : V) (y : W) :=
  P.C (P.q D β b y) + P.dc D β b y • P.e

theorem scalar_eq (P : Scheme V) (v : V) :
    P.equilibrium b c (v-c•P.aux β) ↔ c*P.pivot β = P.m b-P.eta v := by
  rw [Scheme.equilibrium,map_sub,map_smul,smul_eq_mul,pivot_response]
  constructor <;> intro h <;> linarith only [h]

theorem uniquely (hd : P.pivot β≠0) (b v : V) (c : ℝ) :
    P.equilibrium b c (v-c•P.aux β) ↔ c=P.offset β b v := by
  rw [scalar_eq,Scheme.offset,eq_div_iff hd]

theorem obstruction (hd : P.pivot β=0) (b v : V) (c : ℝ) :
    P.equilibrium b c (v-c•P.aux β) ↔ P.m b=P.eta v := by
  rw [scalar_eq,hd,mul_zero,eq_comm,sub_eq_zero]

theorem corrected (hd : P.pivot β≠0) (b : V) (D : W →ₗ[ℝ] V) (y : W) :
    P.equilibrium b (P.dc D β b y) (P.q D β b y) :=
  (uniquely hd b (state P.H D b y) _).mpr rfl

theorem pin_correction (hl : P.pinnedAt l) (β : ℝ) (b : V) (D : W →ₗ[ℝ] V) (y : W) :
    l (P.q D β b y) = β*P.dc D β b y := by
  simp only [Scheme.q,Scheme.adjust,Scheme.dc,state,Scheme.aux,Scheme.h,map_sub,map_smul,
    hl.2,hl.1,smul_eq_mul]
  ring

end Kasumi.BandPivot
#print axioms Kasumi.BandPivot.scalar_eq
#print axioms Kasumi.BandPivot.uniquely
#print axioms Kasumi.BandPivot.obstruction
#print axioms Kasumi.BandPivot.corrected
#print axioms Kasumi.BandPivot.pin_correction
