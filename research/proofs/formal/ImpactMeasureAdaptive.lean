import ImpactMeasureSensor

/-! Sequential designs can depend on exact earlier replies and stop at a data-dependent time. The baseline history selects the relevant rows. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Observation
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} [Fintype ι]

inductive Policy (ι : Type*) where
  | stop
  | read (a : ι → ℝ) (next : ℝ → Policy ι)

def replies : Policy ι → (ι → ℝ) → List ℝ
  | .stop, _ => []
  | .read a next, b => (a ⬝ᵥ b) :: replies (next (a ⬝ᵥ b)) b

def asked : Policy ι → (ι → ℝ) → List (ι → ℝ)
  | .stop, _ => []
  | .read a next, b => a :: asked (next (a ⬝ᵥ b)) b

def catalogue (P : Policy ι) (b : ι → ℝ) := (asked P b).get

theorem reply_equiv (P : Policy ι) (b v : ι → ℝ) :
    replies P (b+v) = replies P b ↔ ∀ a ∈ asked P b, a ⬝ᵥ v = 0 := by
  induction P with
  | stop => simp [replies,asked]
  | read a next ih =>
    rw [replies,replies,asked,List.cons.injEq]
    by_cases he : a ⬝ᵥ v = 0
    · rw [dotProduct_add,he,add_zero,ih]
      simp [he]
    · simp [dotProduct_add,he]

theorem baseline (P : Policy ι) (b v : ι → ℝ) :
    replies P (b+v) = replies P b ↔ ∀ j, catalogue P b j ⬝ᵥ v = 0 := by
  rw [reply_equiv]
  refine ⟨fun h j => h _ (List.get_mem _ _),fun h a ha => ?_⟩
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ha
  exact h j

end Kasumi.Impact.Envelope.Observation
#print axioms Kasumi.Impact.Envelope.Observation.reply_equiv
#print axioms Kasumi.Impact.Envelope.Observation.baseline
