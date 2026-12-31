import ImpactGridBoxPrepared

/-!
The paired and separate evaluators accept exactly the same inputs and
return equal rational endpoints, including in the frozen case.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

variable {a : Prepared} {U C ν k : ℚ}

theorem prepare_iff (p : ℕ) (T : ℚ) (d : Grid) :
    (∃ a, prepare p T d = some a) ↔ 0 < T ∧ T ≤ 100 := by
  unfold prepare
  split <;> simp_all

theorem prepare_spec (he : prepare p T d = some a) :
    factors p T d = some a.factors ∧ a.damping = factoredDamping p T d ∧
    ∀ U C ν k, increment p T U C ν k d = some (a.forward U C ν k) := by
  have h := (prepare_iff p T d).mp ⟨a,he⟩
  rw [prepare,dif_pos h,Option.some.injEq] at he
  subst a
  rw [assemble_factors p h.1 h.2 d]
  refine ⟨factors_some p h.1 h.2 d,assemble_damping p h.1 d,?_⟩
  intro U C ν k
  rw [assemble_forward]
  exact increment_some p h.1 h.2 U C ν k d

theorem prepare_holds (he : prepare p T d = some a) :
    Covers T d a.factors ∧ Signed d a.factors ∧
    Holds (expanded a.damping) (damping (meshStep T d.n) d.n d.j) ∧
    (expanded a.damping).hi < 0 ∧
    ∀ U C ν k : ℚ, Holds (a.forward U C ν k) (SurveyApp.forwardIncrements T U C ν k d) := by
  obtain ⟨ht,hu⟩ := (prepare_iff p T d).mp ⟨a,he⟩
  obtain ⟨hf,hs,hy⟩ := prepare_spec he
  rw [hs]
  exact ⟨factors_holds ht hu hf,factors_signed ht hu hf,factored_holds p ht hu d,
    factored_negative p ht hu d,fun U C ν k => increment_holds ht hu (hy U C ν k)⟩

theorem pairRun_eq (p : ℕ) (T U C ν k : ℚ) (d : Grid) :
    pairRun p T U C ν k d =
      (factors p T d).bind fun s => (increment p T U C ν k d).map fun y => (s,y) := by
  unfold pairRun prepare factors increment
  split
  · rename_i h
    change some ((assemble p T d h.1).factors,(assemble p T d h.1).forward U C ν k) =
      some (weights p T d h.1,total p T U C ν k d h.1)
    rw [assemble_factors p h.1 h.2 d,assemble_forward]
  rfl

theorem pairRun_holds {s : Factors} {y : Box}
    (he : pairRun p T U C ν k d = some (s,y)) :
    Covers T d s ∧ Holds y (SurveyApp.forwardIncrements T U C ν k d) := by
  rw [pairRun] at he
  cases ha : prepare p T d with
  | none => simp [ha] at he
  | some a =>
    rw [ha] at he
    change some (a.factors,a.forward U C ν k) = some (s,y) at he
    rw [Option.some.injEq,Prod.mk.injEq] at he
    rw [←he.1,←he.2]
    have h := prepare_holds ha
    exact ⟨h.1,h.2.2.2.2 U C ν k⟩

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.prepare_iff
#print axioms Kasumi.Impact.Port.GridBox.prepare_spec
#print axioms Kasumi.Impact.Port.GridBox.prepare_holds
#print axioms Kasumi.Impact.Port.GridBox.pairRun_eq
#print axioms Kasumi.Impact.Port.GridBox.pairRun_holds
