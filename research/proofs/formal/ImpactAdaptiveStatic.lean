import ImpactAdaptiveBudget

/-! Compile the extracted signed rows into a fixed survey. Its query list and its output are independent of all off-list answers. -/
noncomputable section
namespace Kasumi.Impact.Port.Adaptive
open Cone Finset

open Atlas.Cylinder Hull.Acquisition
variable {Q J : Type} {n : ℕ} {A : Q → (J → ℝ) →ₗ[ℝ] ℝ}
variable {G : Fin 8 → (J → ℝ) →ₗ[ℝ] ℝ} {e y : Q → ℝ} {x v : J → ℝ}
variable {U : Set (J → ℝ)} {tr : Survey Q n} {R : EightVector} {a : ℝ}


theorem listed (D : Fin n → Q) (F : (Fin n → ℝ) → EightVector) (y : Q → ℝ) :
    asked y (staticSurvey D F) = List.ofFn D := by
  induction n with
  | zero => rfl
  | succ n ih => rw [staticSurvey,asked,List.ofFn_succ,ih]

def linearSurvey (qs : List Q) (w : Fin 8 → Fin qs.length → ℝ) : Survey Q qs.length :=
  staticSurvey qs.get fun b j => pair (w j) b

theorem same_list (qs : List Q) (w : Fin 8 → Fin qs.length → ℝ)
    (hn : qs.Nodup) (y : Q → ℝ) : used y (linearSurvey qs w) = qs := by
  classical
  rw [used,linearSurvey,listed,List.ofFn_get,hn.dedup]

theorem compile {qs : List Q} (h : Budget A G e qs R) :
    ∃ w : Fin 8 → Fin qs.length → ℝ,
      Accurate A G e Set.univ (linearSurvey qs w) R := by
  obtain ⟨w,hw⟩ := h
  refine ⟨w,fun x _ y hy j => ?_⟩
  rw [linearSurvey,static_run,abs_sub_comm]
  refine (charge_bound (e:=e ∘ qs.get) (hw j).1 x ?_).trans (hw j).2
  intro k
  exact (abs_sub_comm _ _).le.trans (hy (qs.get k))

theorem linearize [Fintype J] (hc : Accurate A G e U tr R) (hr : Room G U x a)
    (ha : 0 < a) (hb : ∀ j, R j < a) (he : ∀ i, 0 ≤ e i) :
    let qs := used (Exact A x) tr
    qs.length ≤ n ∧ qs.Nodup ∧
      ∃ w : Fin 8 → Fin qs.length → ℝ,
        (∀ y, used y (linearSurvey qs w) = qs) ∧
        Accurate A G e Set.univ (linearSurvey qs w)
          (fun j => R j - |bias G x (Exact A x) tr j|) := by
  obtain ⟨w,hw⟩ := compile (exact_budget hc hr ha hb he)
  exact ⟨used_budget _ _,distinct _ _,w,same_list _ _ (distinct _ _),hw⟩

end Kasumi.Impact.Port.Adaptive
#print axioms Kasumi.Impact.Port.Adaptive.listed
#print axioms Kasumi.Impact.Port.Adaptive.same_list
#print axioms Kasumi.Impact.Port.Adaptive.compile
#print axioms Kasumi.Impact.Port.Adaptive.linearize
