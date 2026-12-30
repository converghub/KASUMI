import ImpactAdaptiveTrace

/-! Exact budget criterion with unrestricted per-visit noise. Sufficiency uses linear combinations of readings, without an optimization step on live data. -/
noncomputable section
namespace Kasumi.Impact.Port.Adaptive
open Cone Finset

open Atlas.Cylinder Hull.Acquisition
variable {Q J : Type} {n : ℕ} {A : Q → (J → ℝ) →ₗ[ℝ] ℝ}
variable {G : Fin 8 → (J → ℝ) →ₗ[ℝ] ℝ} {e y : Q → ℝ} {x v : J → ℝ}
variable {U : Set (J → ℝ)} {tr : Survey Q n} {R : EightVector} {a : ℝ}


variable {accept : List Q → Prop} {qs : List Q}

theorem realize (h : Budget A G e qs R) (hn : qs.Nodup) (hq : accept qs)
    (U : Set (J → ℝ)) :
    ∃ w : Fin 8 → Fin qs.length → ℝ, Robust A G e U (linearSurvey qs w) accept R := by
  classical
  obtain ⟨w,hw⟩ := h
  refine ⟨w,fun x _ u z hu => ?_⟩
  obtain ⟨rfl,b,hb,rfl⟩ := inspect hu
  rw [List.ofFn_get,hn.dedup]
  refine ⟨hq,fun j => ?_⟩
  rw [abs_sub_comm]
  exact (charge_bound (b:=b) (e:=e ∘ qs.get) (hw j).1 x
    (fun i => (abs_sub_comm _ _).le.trans (hb i))).trans (hw j).2

theorem fresh_frontier [Fintype J] (h : Thick G U) (he : ∀ i, 0 ≤ e i)
    (accept : List Q → Prop) (n : ℕ) (R : EightVector) :
    (∃ m ≤ n, ∃ tr : Survey Q m, Robust A G e U tr accept R) ↔
    ∃ qs : List Q, qs.length ≤ n ∧ qs.Nodup ∧ accept qs ∧ Budget A G e qs R := by
  constructor
  · rintro ⟨m,hm,tr,hc⟩
    exact (global_frontier h he accept n R).mp ⟨m,hm,tr,repeated hc⟩
  rintro ⟨qs,hl,hn,hq,hb⟩
  obtain ⟨w,hw⟩ := realize hb hn hq U
  exact ⟨_,hl,_,hw⟩

end Kasumi.Impact.Port.Adaptive
#print axioms Kasumi.Impact.Port.Adaptive.realize
#print axioms Kasumi.Impact.Port.Adaptive.fresh_frontier
