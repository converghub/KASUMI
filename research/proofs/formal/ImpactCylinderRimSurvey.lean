import ImpactCylinderRimRankFixed
import ImpactCylinderRimKnownOpt

/-! Finite decision trees for heat measurements. A device may stop
early and choose each next chamber after seeing all preceding readings.
No regularity of the choice rules or the final decoder is required. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface


inductive Survey (Q : Type) : ℕ → Type
  | finish {n : ℕ} (result : EightVector) : Survey Q n
  | ask {n : ℕ} (d : Q) (next : ℝ → Survey Q n) : Survey Q (n+1)

variable {Q : Type} {n : ℕ}

def surveyRun (F : Q → ℝ) : {n : ℕ} → Survey Q n → EightVector
  | _,.finish x => x
  | _,.ask d next => surveyRun F (next (F d))

def visited (F : Q → ℝ) (d₀ : Q) : {n : ℕ} → Survey Q n → Fin n → Q
  | _,.finish _ => fun _ => d₀
  | _,.ask d next => Fin.cons d (visited F d₀ (next (F d)))

theorem common_answers (F G : Q → ℝ) (d₀ : Q) (s : Survey Q n)
    (h : ∀ i, F (visited F d₀ s i) = G (visited F d₀ s i)) :
    surveyRun F s = surveyRun G s := by
  induction s with
  | finish => rfl
  | ask d next ih =>
    have hd : F d = G d := h 0
    rw [surveyRun,surveyRun,← hd]
    exact ih _ fun i => by simpa [visited] using h i.succ

def staticSurvey : {n : ℕ} → (Fin n → Q) → ((Fin n → ℝ) → EightVector) → Survey Q n
  | 0,_,H => .finish (H 0)
  | n+1,D,H => .ask (D 0) fun a =>
    staticSurvey (fun i : Fin n => D i.succ) fun y => H (Fin.cons a y)

theorem static_run (F : Q → ℝ) (D : Fin n → Q) (H : (Fin n → ℝ) → EightVector) :
    surveyRun F (staticSurvey D H) = H (F ∘ D) := by
  induction n with
  | zero =>
    rw [staticSurvey,surveyRun]
    exact congrArg H (Subsingleton.elim _ _)
  | succ n ih =>
    rw [staticSurvey,surveyRun,ih]
    apply congrArg H
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simp

def extendSurvey (d : Q) (k : ℕ) (s : Survey Q n) : Survey Q (n+k) :=
  match k with
  | 0 => s
  | j+1 => .ask d fun _ => extendSurvey d j s

theorem extended_run (F : Q → ℝ) (d : Q) (k : ℕ) (s : Survey Q n) :
    surveyRun F (extendSurvey d k s) = surveyRun F s := by
  induction k with
  | zero => rfl
  | succ j ih => exact ih

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.common_answers
#print axioms Kasumi.Impact.Atlas.Cylinder.static_run
#print axioms Kasumi.Impact.Atlas.Cylinder.extended_run
