import PressureWorkEnergy

/-! Restrict only in the proof. The original ambient CG recurrence, including its freeze test, produces the lifted states exactly. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
open ExactCG
variable {I : Type*} [Fintype I] (T : Vec I →ₗ[ℝ] Vec I) (K : Submodule ℝ (Vec I))
  (st : ∀ u ∈ K, T u ∈ K)

def liftState (p : Vec I) (z : State K) : State (Vec I) :=
  ⟨p+z.x,(z.r : Vec I),(z.p : Vec I)⟩
def induced := (dot I).domRestrict₁₂ K K

variable (p : Vec I) (z : State K)
omit [Fintype I] in
theorem lift_zero : (liftState K p z).r=0 ↔ z.r=0 :=
  ⟨fun e => Subtype.ext e,fun e => by rw [liftState,e]; rfl⟩

theorem lift_alpha :
    alpha (dot I) T (liftState K p z) = alpha (induced K) (T.restrict st) z := rfl

theorem lift_residual :
    ExactCG.residual (dot I) T (liftState K p z) =
      (ExactCG.residual (induced K) (T.restrict st) z : K).val := rfl

theorem lift_beta :
    beta (dot I) T (liftState K p z) = beta (induced K) (T.restrict st) z := rfl

theorem lift_step :
    step (dot I) T (liftState K p z) =
      liftState K p (step (induced K) (T.restrict st) z) := by
  rw [step,step,lift_zero]
  split_ifs
  · rfl
  dsimp only [nextState,liftState]
  rw [add_assoc]
  rfl

theorem lift_run (b : Vec I) (hb : b-T p ∈ K) (n : ℕ) :
    run (dot I) T b p n =
    liftState K p (run (induced K) (T.restrict st) (⟨b-T p,hb⟩ : K) 0 n) := by
  induction n with
  | zero => simp [run,liftState]
  | succ n ih => rw [run,ih,lift_step,run]

theorem lift_solve (b : Vec I) (hb : b-T p ∈ K) (n : ℕ) :
    solve (dot I) T b p n =
    p+(solve (induced K) (T.restrict st) (⟨b-T p,hb⟩ : K) 0 n : K).val := by
  rw [solve,lift_run _ _ st p b hb]
  rfl

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.lift_zero
#print axioms Kasumi.PressureWork.lift_alpha
#print axioms Kasumi.PressureWork.lift_residual
#print axioms Kasumi.PressureWork.lift_beta
#print axioms Kasumi.PressureWork.lift_step
#print axioms Kasumi.PressureWork.lift_run
#print axioms Kasumi.PressureWork.lift_solve
