import ImpactSurveyEvidence
import ImpactPortWorst

/-! Rational schedule data as shipped in the measurement files. The resolution of the display does not enter any trial. -/
noncomputable section
namespace Kasumi.Impact.Port.SurveyApp
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas Atlas.Cylinder
open Rail.AppMaterial (Inputs Legal rig vessel)
open TrackingLens (amount amount_pos duration_pos duration_le signal app_response rate rate_mem)
open Design (Grid Channel)

variable {z : Inputs} (e : Legal z) {q p r t : ℝ} {m n j : ℕ}


structure Tags where
  m : ℕ
  n : ℕ
  j : ℕ
  deriving DecidableEq

def tags (d : Grid) : Tags := ⟨d.m,d.n,d.j⟩

def location : Design.Channel → Option Tags
  | .flat | .wide => none
  | .output d => some (tags d)

def replay (T : ℚ) : Fin 5 → Option Tags :=
  ![none,none,some ⟨1,1,5*⌈T⌉₊⟩,some ⟨1,1,0⟩,
    some (if T ≤ 7/4 then ⟨1,64,2⟩ else ⟨1,max 8 ⌈2*T⌉₊,0⟩)]

def probes (d : Grid) : Fin 3 → Option Tags :=
  ![some (tags d),some (tags (frozen d)),some (tags (second d))]

theorem round_up (T : ℚ) : ⌈(T:ℝ)⌉₊ = ⌈T⌉₊ := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    exact_mod_cast Nat.le_ceil T
  rw [Nat.ceil_le]
  exact_mod_cast Nat.le_ceil (T:ℝ)

theorem scheduled (T : ℚ) :
    location ∘ Design.plan T = replay T := by
  have h : ((T:ℝ) ≤ 7/4) ↔ T ≤ 7/4 := by
    simpa using (Rat.cast_le (K:=ℝ) (p:=T) (q:=7/4))
  have e : ⌈2*(T:ℝ)⌉₊ = ⌈2*T⌉₊ := by
    simpa using round_up (2*T)
  funext i
  fin_cases i <;> simp [location,Design.plan,tags,replay,Design.sweeps,round_up,
    Design.count,Design.last,Design.largeCount,h,e,Nat.mul_comm]
  split <;> rfl

def halfRegime (T : ℚ) (d : Grid) :=
  let h := T / d.n
  (h/(1+h))^d.j ≤ 1/2

theorem half_iff (T : ℚ) (d : Grid) :
    eps (meshStep T d.n) d.j ≤ 1/2 ↔ halfRegime T d := by
  unfold halfRegime eps Relax.fraction meshStep
  simpa using (Rat.cast_le (K:=ℝ) (p:=(T/(d.n:ℚ)/(1+T/d.n))^d.j) (q:=1/2))

end Kasumi.Impact.Port.SurveyApp
#print axioms Kasumi.Impact.Port.SurveyApp.round_up
#print axioms Kasumi.Impact.Port.SurveyApp.scheduled
#print axioms Kasumi.Impact.Port.SurveyApp.half_iff
