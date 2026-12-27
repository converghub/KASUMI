import SparseRule

/-! An exact six-component minimax test at sparsely sampled, possibly very high powers with different bounded noise budgets. -/
noncomputable section
namespace Kasumi.Buried.Moment.Sparse
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {R W : Train a} {d e : ℝ} {P Q : ℝ[X]}

variable {F G H J : ℝ → ℝ} {U : Finset ℝ} {R₀ R₁ : Finset ℕ} {c b₀ : ℕ → ℝ}

variable {o : ℝ} {I : Finset ℕ} {v : ℝ}

variable {ε τ z₀ : ℕ → ℝ} {t radius : ℝ}

variable (D₀ : ℝ) (u : ℝ → ℝ) (b₁ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

open Kasumi.PressureScan Kasumi.BuriedFV
variable {steps : List ℝ}

def robust (o : ℝ) (a : Range) (N : ℕ) (I : Finset ℕ) (τ ε : ℕ → ℝ) (steps : List ℝ) (r : ℝ)
    (Z : History a 1 → (ℕ → ℝ) → Components) :=
  ∀ (H : History a 1) (z : ℕ → ℝ) (S : Train a), reports D₀ u b₁ α L hL o a N I τ ε H z S →
    Within r (exactTerms D₀ α L hL u b₁ S steps) (Z H z)

def decoder (a : Range) (N : ℕ) (steps : List ℝ)
    (E : History a 1 → (ℕ → ℝ) → ℝ) (H : History a 1) (z : ℕ → ℝ) :=
  assemble a N steps (E H z) ((∑ i, H.internal steps.sum i)-(∑ i, H.internal 0 i))
    (changeExact a steps.sum)

theorem lift (g : Schedule a steps) {E : History a 1 → (ℕ → ℝ) → ℝ}
    (h : reliable D₀ u b₁ α L hL o a N I τ ε steps.sum radius E) :
    robust D₀ u b₁ α L hL o a N I τ ε steps radius (decoder a N steps E) := by
  intro H z S hS
  have hg : (∑ i, H.internal steps.sum i)-(∑ i, H.internal 0 i) = gross S steps.sum := by
    rw [←hS.2.1]
    exact train_increase D₀ α L hL u b₁ S steps.sum
  rw [decoder,exact_direct D₀ α L hL u b₁ S g,hS.1,hg,ideal_error]
  exact h _ _ _ hS

theorem six (g : Schedule a steps) :
    (∃ Z, robust D₀ u b₁ α L hL o a N I τ ε steps radius Z) ↔
    (∃ E, reliable D₀ u b₁ α L hL o a N I τ ε steps.sum radius E) := by
  constructor
  · rintro ⟨Z,hZ⟩
    exact ⟨fun H z => (Z H z).shock,fun H z S hS => (hZ H z S hS).shock⟩
  rintro ⟨E,hE⟩
  exact ⟨_,lift D₀ u b₁ α L hL g hE⟩

theorem joint (hx₀ : o≤a.lo) (g : Schedule a steps) (hv : valid I ε) (hu : ∀ i∈I, 0≤τ i) :
    (∃ Z, robust D₀ u b₁ α L hL o a N I τ ε steps radius Z) ↔ test o a N I ε steps.sum radius :=
  (six D₀ u b₁ α L hL g).trans (minimax D₀ u b₁ α L hL hx₀ hv hu (allowed_time g))

end Kasumi.Buried.Moment.Sparse
#print axioms Kasumi.Buried.Moment.Sparse.lift
#print axioms Kasumi.Buried.Moment.Sparse.six
#print axioms Kasumi.Buried.Moment.Sparse.joint
