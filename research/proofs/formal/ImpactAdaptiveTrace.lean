import ImpactAdaptiveFrontier

/-! Each visit can return a fresh adversarial value, even on a repeated query. This strengthens the guarantee of the extracted fixed surveys. -/
noncomputable section
namespace Kasumi.Impact.Port.Adaptive
open Cone Finset

open Atlas.Cylinder Hull.Acquisition
variable {Q J : Type} {n : ℕ} {A : Q → (J → ℝ) →ₗ[ℝ] ℝ}
variable {G : Fin 8 → (J → ℝ) →ₗ[ℝ] ℝ} {e y : Q → ℝ} {x v : J → ℝ}
variable {U : Set (J → ℝ)} {tr : Survey Q n} {R : EightVector} {a : ℝ}


inductive Trace {Q : Type} (F e : Q → ℝ) :
    {m : ℕ} → Survey Q m → List Q → EightVector → Prop
  | done {m : ℕ} (z : EightVector) : Trace F e (Survey.finish (n:=m) z) [] z
  | step {m : ℕ} {i : Q} {c : ℝ → Survey Q m} {b : ℝ} {qs : List Q} {z : EightVector}
      (hb : |b-F i| ≤ e i) (hs : Trace F e (c b) qs z) :
      Trace F e (.ask i c) (i::qs) z

variable {F : Q → ℝ} {qs : List Q} {z : EightVector}

theorem fixed (t : Survey Q n) (hy : ∀ i, |y i-F i| ≤ e i) :
    Trace F e t (asked y t) (surveyRun y t) := by
  induction t with
  | finish => exact .done _
  | ask i c ih => exact .step (hy i) (ih (y i))

theorem inspect {D : Fin n → Q} {H : (Fin n → ℝ) → EightVector}
    (h : Trace F e (staticSurvey D H) qs z) :
    qs = List.ofFn D ∧ ∃ b, (∀ i, |b i-F (D i)| ≤ e (D i)) ∧ z = H b := by
  induction n generalizing qs with
  | zero =>
    rw [staticSurvey] at h
    cases h
    exact ⟨rfl,0,fun i => Fin.elim0 i,rfl⟩
  | succ n ih =>
    rw [staticSurvey] at h
    cases h with
    | @step _ _ _ u _ _ hu ht =>
      obtain ⟨rfl,b,hb,rfl⟩ := ih ht
      refine ⟨List.ofFn_succ.symm,Fin.cons u b,?_,rfl⟩
      intro i
      cases i using Fin.cases with
      | zero => exact hu
      | succ j => simpa using hb j

open scoped Classical

def Robust (A : Q → (J → ℝ) →ₗ[ℝ] ℝ) (G : Fin 8 → (J → ℝ) →ₗ[ℝ] ℝ)
    (e : Q → ℝ) (U : Set (J → ℝ)) (tr : Survey Q n)
    (accept : List Q → Prop) (R : EightVector) :=
  ∀ x ∈ U, ∀ qs z, Trace (Exact A x) e tr qs z →
    accept qs.dedup ∧ ∀ j, |z j-G j x| ≤ R j

theorem repeated {accept : List Q → Prop} (h : Robust A G e U tr accept R) :
    Respects A e U tr accept ∧ Accurate A G e U tr R :=
  ⟨fun x hx _ hy => (h x hx _ _ (fixed _ hy)).1,
    fun x hx _ hy => (h x hx _ _ (fixed _ hy)).2⟩

end Kasumi.Impact.Port.Adaptive
#print axioms Kasumi.Impact.Port.Adaptive.fixed
#print axioms Kasumi.Impact.Port.Adaptive.inspect
#print axioms Kasumi.Impact.Port.Adaptive.repeated
