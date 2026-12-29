import FreeTests
import FreeMeasure

/-! No topology on the parameter domain or rank hypothesis on the
sensors. Predictor validity quantifies over every probability law on
which the requested statistics exist, including all finite laws. -/
noncomputable section
namespace Kasumi.Thermal.Free
open MeasureTheory PhaseAffine Finset

variable {X J : Type*} [Fintype J] {A : J → X → ℝ} {f : X → ℝ} {ε : J → ℝ} {r : ℝ}

def Predict [MeasurableSpace X] (A : J → X → ℝ) (ε : J → ℝ) (f : X → ℝ)
    (r : ℝ) (R : (J → ℝ) → ℝ) :=
  ∀ (μ : Measure X) [IsProbabilityMeasure μ], Integrable f μ →
    (∀ j, Integrable (A j) μ) → ∀ y, (∀ j, |y j - ∫ x, A j x ∂μ| ≤ ε j) →
      |(∫ x, f x ∂μ) - R y| ≤ r

theorem atomic_test [MeasurableSpace X] [MeasurableSingletonClass X] {R : (J → ℝ) → ℝ}
    (h : Predict A ε f r R) : Tests A ε f r := by
  intro z p q hp hq hc
  obtain ⟨hy,hy'⟩ := overlap hp hq hc
  obtain ⟨μ,hμ,hm⟩ := atomic z hp
  obtain ⟨ν,hν,hn⟩ := atomic z hq
  let y := middle (see (fun j i => A j (z i)) p) (see (fun j i => A j (z i)) q)
  have h₁ := h μ (hm f).1 (fun j => (hm (A j)).1) y (fun j => by rw [(hm _).2]; exact hy.2 j)
  have h₂ := h ν (hn f).1 (fun j => (hn (A j)).1) y (fun j => by rw [(hn _).2]; exact hy'.2 j)
  rw [(hm f).2] at h₁
  rw [(hn f).2] at h₂
  exact two_points h₁ h₂

/-- All rules on all probability laws versus a single affine rule. -/
theorem minimax [MeasurableSpace X] [MeasurableSingletonClass X]
    (he : ∀ j, 0 ≤ ε j) (hr : 0 ≤ r) :
    (∃ R, Predict A ε f r R) ↔ Dual A ε f r := by
  constructor
  · rintro ⟨R,h⟩
    exact (finite_test he hr).mp (atomic_test h)
  rintro ⟨a,b,h⟩
  exact ⟨fun y => a + dot b y, fun _ _ hf hA _ hy => integral_bound hf hA h hy⟩

/-- If some finite radius works, a best rule exists even for noncompact
domains. A maximizing pair need not exist. -/
theorem best (he : ∀ j, 0 ≤ ε j) (h : ∃ t, 0 ≤ t ∧ Dual A ε f t) :
    ∃ r, 0 ≤ r ∧ Dual A ε f r ∧ ∀ s, 0 ≤ s → Dual A ε f s → r ≤ s := by
  let S := {t : ℝ | 0 ≤ t ∧ Dual A ε f t}
  have hn : S.Nonempty := h
  have hl : 0 ∈ lowerBounds S := fun _ hu => hu.1
  have hr := le_csInf hn hl
  refine ⟨sInf S,hr,(finite_test he hr).mp ?_,fun _ hs hd => csInf_le ⟨0,hl⟩ ⟨hs,hd⟩⟩
  intro z p q hp hq hc
  rw [mul_comm,← div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply le_csInf hn
  intro s hs
  have hu := (finite_test he hs.1).mpr hs.2 z p q hp hq hc
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by rw [mul_comm]; exact hu)

theorem bounded (he : ∀ j, 0 ≤ ε j) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) :
    ∃ r, 0 ≤ r ∧ Dual A ε f r ∧ ∀ s, 0 ≤ s → Dual A ε f s → r ≤ s :=
  best he ⟨B,hB,0,0,by simpa using hf⟩

end Kasumi.Thermal.Free
#print axioms Kasumi.Thermal.Free.atomic_test
#print axioms Kasumi.Thermal.Free.minimax
#print axioms Kasumi.Thermal.Free.best
#print axioms Kasumi.Thermal.Free.bounded
