import ImpactBlockingBudget

/-! Each selected subtable may use its own smooth caloric chart at the same query.
On valid data, exhaustive triple tests decide a new strict pair of readings.
If either new floor is possible by itself, and so is the other, pairs suffice. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

def Possible (t τ σ p q : ℝ) (A : ι → Reading) :=
  ∃ F, screened t (pair τ σ) p q F ∧ Reads A F

theorem restrict_possible {κ : Type*} (f : κ → ι) (h : Possible t τ σ p q A) :
    Possible t τ σ p q (A ∘ f) := by
  obtain ⟨F,hF,hr⟩ := h
  exact ⟨F,hF,subreads f hr⟩

theorem hidden_sub {κ : Type*} (f : κ → ι) (hn : pair τ σ ∉ range (site ∘ A)) :
    pair τ σ ∉ range (site ∘ (A ∘ f)) := by
  rintro ⟨i,hi⟩
  exact hn ⟨f i,hi⟩

theorem enters (ht : 0 < t) (hn : pair τ σ ∉ range (site ∘ A))
    (h : Possible t τ σ p q A) : ∃ v, Strict (sensor t τ σ p q A) v := by
  obtain ⟨F,hF,hr⟩ := h
  exact ⟨_,sensor_enter ht hn hF hr⟩

variable [Finite ι] [Nonempty ι]

theorem chart_triples (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : FitsTable t A) (hn : pair τ σ ∉ range (site ∘ A)) :
    Possible t τ σ p q A ↔ ∀ f : Fin 3 → ι, Possible t τ σ p q (A ∘ f) := by
  refine ⟨fun h f => restrict_possible f h,fun h => ?_⟩
  apply (realization ht hp hq ha hn).mpr
  apply (test_threes ht (unrestricted ht ha hn)).mpr
  exact fun f => enters ht (hidden_sub f hn) (h f)

theorem chart_pairs (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : FitsTable t A) (hn : pair τ σ ∉ range (site ∘ A))
    (hP : Possible t τ σ p 0 A) (hT : Possible t τ σ 0 q A) :
    Possible t τ σ p q A ↔ ∀ f : Fin 2 → ι, Possible t τ σ p q (A ∘ f) := by
  refine ⟨fun h f => restrict_possible f h,fun h => ?_⟩
  apply (realization ht hp hq ha hn).mpr
  apply (test_twos ht (reduce.mp (enters ht hn hP)) (reduce.mp (enters ht hn hT))).mpr
  exact fun f => enters ht (hidden_sub f hn) (h f)

theorem triple_obstruction {K : Subfield ℝ} (hk : Input K t τ σ p q A) (ht : 0 < t)
    (ha : FitsTable t A) (hn : pair τ σ ∉ range (site ∘ A))
    (hf : ¬ ∃ v, Strict (sensor t τ σ p q A) v) :
    ∃ f : Fin 3 → ι, ∃ w, Refutes (width t τ σ p q A) (reindex (embed f) w) ∧
      0 < total (width t τ σ p q A) (reindex (embed f) w) ∧ weightOver K w := by
  rw [test_threes ht (unrestricted ht ha hn),not_forall] at hf
  obtain ⟨f,hf⟩ := hf
  obtain ⟨w,hw,hc,ho⟩ := (obstruction_over (subinput f hk) ht).mp hf
  rw [subrows] at hc
  exact ⟨f,w,extend f hw,hc,ho⟩

theorem pair_obstruction {K : Subfield ℝ} (hk : Input K t τ σ p q A) (ht : 0 < t)
    (hP : Strict (width t τ σ p 0 A) 0) (hT : Strict (width t τ σ 0 q A) 0)
    (hf : ¬ ∃ v, Strict (sensor t τ σ p q A) v) :
    ∃ f : Fin 2 → ι, ∃ w, Refutes (width t τ σ p q A) (reindex (embed f) w) ∧
      0 < total (width t τ σ p q A) (reindex (embed f) w) ∧ weightOver K w := by
  rw [test_twos ht hP hT,not_forall] at hf
  obtain ⟨f,hf⟩ := hf
  obtain ⟨w,hw,hc,ho⟩ := (obstruction_over (subinput f hk) ht).mp hf
  rw [subrows] at hc
  exact ⟨f,w,extend f hw,hc,ho⟩

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.restrict_possible
#print axioms Kasumi.Impact.Envelope.Blocking.hidden_sub
#print axioms Kasumi.Impact.Envelope.Blocking.enters
#print axioms Kasumi.Impact.Envelope.Blocking.chart_triples
#print axioms Kasumi.Impact.Envelope.Blocking.chart_pairs
#print axioms Kasumi.Impact.Envelope.Blocking.triple_obstruction
#print axioms Kasumi.Impact.Envelope.Blocking.pair_obstruction
