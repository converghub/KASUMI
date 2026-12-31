import ImpactAdaptiveStatic

/-! Complete simultaneous attainable budget region, with arbitrary list restrictions on instruments used by feasible histories. An interior tube at the requested scale suffices. -/
noncomputable section
namespace Kasumi.Impact.Port.Adaptive
open Cone Finset

open Atlas.Cylinder Hull.Acquisition
variable {Q J : Type} {n : ℕ} {A : Q → (J → ℝ) →ₗ[ℝ] ℝ}
variable {G : Fin 8 → (J → ℝ) →ₗ[ℝ] ℝ} {e y : Q → ℝ} {x v : J → ℝ}
variable {U : Set (J → ℝ)} {tr : Survey Q n} {R : EightVector} {a : ℝ}


def Respects (A : Q → (J → ℝ) →ₗ[ℝ] ℝ) (e : Q → ℝ)
    (U : Set (J → ℝ)) (tr : Survey Q n) (accept : List Q → Prop) :=
  ∀ x ∈ U, ∀ y, (∀ i, |y i-A i x| ≤ e i) → accept (used y tr)

theorem frontier [Fintype J] (hr : Room G U x a) (ha : 0 < a)
    (hb : ∀ j, R j < a) (he : ∀ i, 0 ≤ e i) (accept : List Q → Prop) (n : ℕ) :
    (∃ m ≤ n, ∃ tr : Survey Q m, Respects A e U tr accept ∧ Accurate A G e U tr R) ↔
    ∃ qs : List Q, qs.length ≤ n ∧ qs.Nodup ∧ accept qs ∧ Budget A G e qs R := by
  constructor
  · rintro ⟨m,hm,t,ht,hc⟩
    have hx : x ∈ U := by
      simpa using hr 0 (fun j => by simpa using ha.le)
    refine ⟨used (Exact A x) t,(used_budget _ _).trans hm,distinct _ _,
      ht x hx _ (fun i => ?_),weaken (exact_budget hc hr ha hb he) (fun j => ?_)⟩
    · simpa [Exact] using he i
    exact sub_le_self _ (abs_nonneg _)
  rintro ⟨qs,hl,hd,hq,h⟩
  obtain ⟨w,hw⟩ := compile h
  refine ⟨_,hl,linearSurvey qs w,fun _ _ y _ => ?_,fun z _ => hw z (Set.mem_univ _)⟩
  rw [same_list _ _ hd]
  exact hq

def Thick (G : Fin 8 → (J → ℝ) →ₗ[ℝ] ℝ) (U : Set (J → ℝ)) :=
  ∀ a : ℝ, 0 < a → ∃ x, Room G U x a

theorem global_frontier [Fintype J] (h : Thick G U)
    (he : ∀ i, 0 ≤ e i) (accept : List Q → Prop) (n : ℕ) (R : EightVector) :
    (∃ m ≤ n, ∃ tr : Survey Q m, Respects A e U tr accept ∧ Accurate A G e U tr R) ↔
    ∃ qs : List Q, qs.length ≤ n ∧ qs.Nodup ∧ accept qs ∧ Budget A G e qs R := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ R univ_nonempty
  have ha : 0 < |R i|+1 := by positivity
  obtain ⟨x,hx⟩ := h _ ha
  exact frontier hx ha (fun j =>
    lt_add_of_le_of_pos ((hi j (mem_univ _)).trans (le_abs_self _)) one_pos) he accept n

end Kasumi.Impact.Port.Adaptive
#print axioms Kasumi.Impact.Port.Adaptive.frontier
#print axioms Kasumi.Impact.Port.Adaptive.global_frontier
