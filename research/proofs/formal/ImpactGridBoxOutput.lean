import ImpactGridBoxFactors
import ImpactSurveyEvidence

/-!
The energy increment follows the stopped trajectory, the prescribed outflow and one
rational shear term. It does not use the eight recovered channels or an exact
reference solution.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

def drainSum (T C ν k : ℚ) (d : Grid) : ℚ :=
  C/(12*(d.m:ℚ)^2)*T*(2*ν-k*(T+step T d)/2)

def total (p : ℕ) (T U C ν k : ℚ) (d : Grid) (ht : 0 < T) :=
  sub (mul (point U) (sub (stoppedLoss p T d) (mul (gridCut p T d ht) (released p T))))
    (point (drainSum T C ν k d))

def increment (p : ℕ) (T U C ν k : ℚ) (d : Grid) : Option Box :=
  if h : 0 < T ∧ T ≤ 100 then some (total p T U C ν k d h.1) else none

variable {U C ν k : ℚ}

theorem deploy (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) (U C ν k : ℚ) (d : Grid) :
    Holds (total p T U C ν k d ht) (SurveyApp.forwardIncrements T U C ν k d) := by
  have h := sub_holds (mul_holds (point_holds U)
    (sub_holds (stoppedLoss_holds p ht d) (mul_holds (gridCut_holds p ht hu d)
      (released_holds p ht hu)))) (point_holds (drainSum T C ν k d))
  have he : (U:ℝ) * (1-approx 1 (meshStep T d.n) d.j d.n ^ 2-
      cut (meshStep T d.n)*(1-Real.exp (-2*(T:ℝ)))) - (drainSum T C ν k d:ℝ) =
      SurveyApp.forwardIncrements T U C ν k d := by
    simp only [SurveyApp.forwardIncrements,stop_square,Relax.factor,eps,Relax.fraction,
      drainSum,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast,
      Rat.cast_add,Rat.cast_sub,cast_step]
    ring
  rw [he] at h
  exact h

theorem increment_some (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) (U C ν k : ℚ) (d : Grid) :
    increment p T U C ν k d = some (total p T U C ν k d ht) := by
  rw [increment,dif_pos ⟨ht,hu⟩]

theorem increment_iff (p : ℕ) (T U C ν k : ℚ) (d : Grid) :
    (∃ s, increment p T U C ν k d = some s) ↔ 0 < T ∧ T ≤ 100 := by
  unfold increment
  split <;> simp_all

theorem increment_holds {s : Box} (ht : 0 < T) (hu : T ≤ 100)
    (he : increment p T U C ν k d = some s) :
    Holds s (SurveyApp.forwardIncrements T U C ν k d) := by
  rw [increment_some p ht hu U C ν k d,Option.some.injEq] at he
  exact he ▸ deploy p ht hu U C ν k d

theorem increment_output {s : Box} {z : Atlas.Rail.AppMaterial.Inputs}
    (e : Atlas.Rail.AppMaterial.Legal z) (hu : z.duration ≤ 100)
    (hU : (U:ℝ) = SurveyApp.kinetic e) (hC : (C:ℝ) = SurveyApp.load e)
    (he : increment p z.duration U C z.nu z.stiffness d = some s) :
    Holds s (SurveyApp.output e d) := by
  rw [SurveyApp.closed_output,←hU,←hC]
  exact increment_holds e.2.2.2.2.2.2.1 hu he

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.deploy
#print axioms Kasumi.Impact.Port.GridBox.increment_some
#print axioms Kasumi.Impact.Port.GridBox.increment_iff
#print axioms Kasumi.Impact.Port.GridBox.increment_holds
#print axioms Kasumi.Impact.Port.GridBox.increment_output
