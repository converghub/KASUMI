import ImpactAdaptiveSlack

/-! Finite lists priced by the exact weighted absolute row sums. No bound on the cardinality of the available instrument menu is required. -/
noncomputable section
namespace Kasumi.Impact.Port.Adaptive
open Cone Finset

open Atlas.Cylinder Hull.Acquisition
variable {Q J : Type} {n : ℕ} {A : Q → (J → ℝ) →ₗ[ℝ] ℝ}
variable {G : Fin 8 → (J → ℝ) →ₗ[ℝ] ℝ} {e y : Q → ℝ} {x v : J → ℝ}
variable {U : Set (J → ℝ)} {tr : Survey Q n} {R : EightVector} {a : ℝ}


def Budget (A : Q → (J → ℝ) →ₗ[ℝ] ℝ) (G : Fin 8 → (J → ℝ) →ₗ[ℝ] ℝ)
    (e : Q → ℝ) (qs : List Q) (R : EightVector) :=
  ∃ w : Fin 8 → Fin qs.length → ℝ, ∀ j,
    LinearRule (A ∘ qs.get) (G j) (w j) ∧
    (∑ k, |w j k| * e (qs.get k)) ≤ R j

variable {qs : List Q}

theorem budget_iff [Fintype J] (he : ∀ i, 0 ≤ e i) :
    Budget A G e qs R ↔ ∀ v, Invisible A e qs v → ∀ j, |G j v| ≤ R j := by
  constructor
  · rintro ⟨w,hw⟩ v hv j
    have h := charge_bound (b:=0) (e:=e ∘ qs.get) (hw j).1 v (fun k => by
      simpa using hv _ (List.get_mem qs k))
    exact le_trans (by simpa [pair] using h) (hw j).2
  intro h
  have hh (j : Fin 8) := (centered (A:=A ∘ qs.get) (L:=G j) (B:=R j)
    (e:=e ∘ qs.get) (fun k => he _)).mp (by
      intro v hv
      refine (le_abs_self _).trans (h v ?_ j)
      intro i hi
      obtain ⟨k,hk⟩ := List.mem_iff_get.mp hi
      rw [←hk]
      exact hv k)
  choose w hw using hh
  exact ⟨w,hw⟩

theorem exact_budget [Fintype J] (hc : Accurate A G e U tr R) (hr : Room G U x a)
    (ha : 0 < a) (hb : ∀ j, R j < a) (he : ∀ i, 0 ≤ e i) :
    Budget A G e (used (Exact A x) tr) (fun j => R j - |bias G x (Exact A x) tr j|) :=
  (budget_iff he).mpr fun _ hv j =>
    le_sub_iff_add_le.mpr (exact_trade hc hr ha hb he hv j)

theorem residual_budget [Fintype J] (hc : Accurate A G e U tr R) (hr : Room G U x a)
    (ha : 0 < a) (hb : ∀ j, R j < a) (hy : ∀ i, |offset A x y i| ≤ e i) :
    Budget A G (slack A e x y) (used y tr) (fun j => R j - |bias G x y tr j|) :=
  (budget_iff (fun i => sub_nonneg.mpr (hy i))).mpr fun _ hv j =>
    le_sub_iff_add_le.mpr (trade hc hr ha hb hy hv j)

theorem weaken (h : Budget A G e qs R) {S : EightVector} (hr : ∀ j, R j ≤ S j) :
    Budget A G e qs S := by
  obtain ⟨w,hw⟩ := h
  exact ⟨w,fun j => ⟨(hw j).1,(hw j).2.trans (hr j)⟩⟩

end Kasumi.Impact.Port.Adaptive
#print axioms Kasumi.Impact.Port.Adaptive.budget_iff
#print axioms Kasumi.Impact.Port.Adaptive.exact_budget
#print axioms Kasumi.Impact.Port.Adaptive.residual_budget
#print axioms Kasumi.Impact.Port.Adaptive.weaken
