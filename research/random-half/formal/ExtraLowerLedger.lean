import ExtraLowerDesign
import LargeLowerValid

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window Band
open Cert


structure Ledger where
  A : Atlas
  R : Bool → ℕ
  T : Bool → ℕ
  M : Bool → ℕ
  F : ℕ → ℕ

namespace Ledger
variable (E : Ledger)

def design : Design where
  L := E.A.layout 512 128 64
  R j := (E.R j:ℝ)/E.A.S
  T j := (E.T j:ℝ)/E.A.S
  M j := (E.M j:ℝ)/E.A.S
  F x := (E.F x:ℝ)/E.A.S

def blend (j : Bool) (x : ℕ) :=
  (64-x%64)*E.A.X j (x/64)+(x%64)*E.A.X j (x/64+1)

def diff (j : Bool) (x : ℕ) := delta (E.A.X j (x/64)) (E.A.X j (x/64+1))

def hor (j : Bool) (x : ℕ) :=
  E.blend j x * E.R j + E.diff j x *
    reach E.A.lengths (E.A.limit j) (E.A.R j) 64 (x%64) E.A.n

def ver (j : Bool) (x : ℕ) :=
  Cert.point (E.A.X j) 64 x * E.T j + E.diff j x * E.M j

def H (x : ℕ) := E.hor true x + E.hor false x
def V (x : ℕ) := E.ver true x + E.ver false x
def U (x : ℕ) := E.blend true x * E.M true + E.blend false x * E.M false
def Z := E.A.D*E.A.S
def drift (x : ℕ) := E.F x * E.A.D
def ridge (x : ℕ) := E.A.z * E.A.B 64 x - 2*E.drift x
def span (x : ℕ) := delta (E.A.z*E.A.M 64 x + E.drift x) (E.drift (x+1))

def check (x : ℕ) :=
  decide (E.A.M 64 x ≤ E.A.D) &&
  decide (E.drift x + E.H x ≤ E.Z) &&
  decide (2*E.drift x ≤ E.A.z * E.A.B 64 x) &&
  decide (224*E.ridge x+E.U x ≤ 64*E.Z) &&
  decide (112*E.ridge x+32*(E.drift x+E.H x)+E.U x ≤ 64*E.Z) &&
  decide (8*E.span x*E.A.g+E.V x*E.A.S ≤ E.Z*E.A.S)

theorem blend_eq (j : Bool) (x : ℕ) :
    Bridge.blend (E.design.L.X j) 64 x = (E.blend j x:ℝ)/E.A.D := by
  have hx : x%64 ≤ 64 := by omega
  simp only [Bridge.blend,Window.start,design,Atlas.layout,interp,blend,
    Nat.cast_add,Nat.cast_mul,Nat.cast_sub hx,Nat.cast_ofNat]
  ring

theorem diff_eq (j : Bool) (x : ℕ) :
    |Bridge.diff (E.design.L.X j) 64 x| = (E.diff j x:ℝ)/E.A.D := by
  simp only [Bridge.diff,design,Atlas.layout,interp,diff,delta_cast,← sub_div,abs_div,Nat.abs_cast]

theorem H_eq (x : ℕ) : E.design.chargeH x = (E.H x:ℝ)/E.Z := by
  simp only [Design.chargeH,E.blend_eq,E.diff_eq,Fintype.sum_bool]
  simp only [design,Atlas.layout,
    reach_eq,H,hor,Z,Nat.cast_add,Nat.cast_mul,add_div,div_mul_div_comm]

theorem U_eq (x : ℕ) : E.design.extra x = (E.U x:ℝ)/E.Z := by
  simp only [Design.extra,E.blend_eq,Fintype.sum_bool]
  simp only [design,U,Z,
    Nat.cast_add,Nat.cast_mul,add_div,div_mul_div_comm]

theorem V_eq (x : ℕ) : E.design.chargeV x = (E.V x:ℝ)/E.Z := by
  simp only [Design.chargeV,E.diff_eq,Fintype.sum_bool]
  simp only [design,Atlas.layout,Cert.point_eq,
    V,ver,Z,Nat.cast_add,Nat.cast_mul,add_div,div_mul_div_comm]

end Ledger

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Ledger.H_eq
#print axioms Kasumi.Grid.Extra.Ledger.U_eq
#print axioms Kasumi.Grid.Extra.Ledger.V_eq
