import BandPivotMargin
import BandPressure

/-! All data the implementation needs for its scalar correction. A and
the pressure pin functional only enter the correctness hypotheses. -/
noncomputable section
namespace Kasumi.BandPivot
open BandGauge
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {A : V →ₗ[ℝ] V} {D : W →ₗ[ℝ] V} {T : V →ₗ[ℝ] W}
variable {l : V →ₗ[ℝ] ℝ} {z w b : V} {β c c₀ : ℝ}

structure Scheme (V : Type*) [AddCommGroup V] [Module ℝ V] where
  S : V →ₗ[ℝ] V
  C : V →ₗ[ℝ] V
  H : V →ₗ[ℝ] V
  m : V →ₗ[ℝ] ℝ
  e : V

variable (P : Scheme V)

def Scheme.chi := P.S P.e
def Scheme.eta := P.m.comp (P.S.comp P.C)
def Scheme.mass := P.m P.chi
def Scheme.alpha := P.eta P.e
def Scheme.h := P.H P.chi
def Scheme.aux (β : ℝ) := P.h - β • P.e
def Scheme.d := P.mass - P.eta P.h
def Scheme.pivot (β : ℝ) := P.d + P.alpha * β
def Scheme.shift (γ : ℝ) := least P.d P.alpha P.mass γ

def Scheme.pinnedAt (l : V →ₗ[ℝ] ℝ) : Prop := l P.e=1 ∧ ∀ v, l (P.H v)=0

def Scheme.equilibrium (b : V) (c : ℝ) (q : V) := P.eta q+c*P.mass=P.m b

theorem law : TotalLaw P.m P.S P.C 1 P.eta := by
  intro q
  rw [one_mul]
  rfl

theorem pivot_response (β : ℝ) : P.pivot β = P.mass-P.eta (P.aux β) := by
  rw [Scheme.aux,map_sub,map_smul,smul_eq_mul,Scheme.pivot,Scheme.d,Scheme.alpha]
  ring

theorem pivot_safe {γ : ℝ} (hα : 0<P.alpha) (hB : 0<P.mass) (hγ : 0<γ) :
    0≤P.shift γ ∧ γ*P.mass≤P.pivot (P.shift γ) ∧ 0<P.pivot (P.shift γ) :=
  safe hα hB hγ P.d

theorem pivot_characterization (hα : 0<P.alpha) (γ β : ℝ) :
    P.shift γ ≤ β ↔ 0≤β ∧ γ*P.mass≤P.pivot β := minimal hα

theorem pivot_exact (hα : 0<P.alpha) (γ : ℝ) :
    P.pivot (P.shift γ) = max P.d (γ*P.mass) := value hα _ _ _

theorem pivot_legacy (hα : 0<P.alpha) (γ : ℝ) :
    P.shift γ=0 ↔ γ*P.mass≤P.d := no_move hα

theorem total_residual (b : V) (c : ℝ) (q : V) :
    P.m (residual P.S P.C b P.e c q) = P.eta q + c*P.mass - P.m b := by
  rw [residual,map_sub,map_add,map_smul,map_add,map_smul,smul_eq_mul]
  rfl

end Kasumi.BandPivot
#print axioms Kasumi.BandPivot.law
#print axioms Kasumi.BandPivot.pivot_response
#print axioms Kasumi.BandPivot.pivot_safe
#print axioms Kasumi.BandPivot.pivot_characterization
#print axioms Kasumi.BandPivot.pivot_exact
#print axioms Kasumi.BandPivot.pivot_legacy
#print axioms Kasumi.BandPivot.total_residual
