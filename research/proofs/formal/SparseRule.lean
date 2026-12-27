import SparseDiameter

/-! Pointwise optimal recovery implies a sharp uniform risk with one exact linear channel and arbitrary independently corrupted powers. -/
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

def reliable (o : ℝ) (a : Range) (N : ℕ) (I : Finset ℕ) (τ ε : ℕ → ℝ) (t r : ℝ)
    (E : History a 1 → (ℕ → ℝ) → ℝ) :=
  ∀ (H : History a 1) (z : ℕ → ℝ) (S : Train a), reports D₀ u b₁ α L hL o a N I τ ε H z S →
    |readShock D₀ u b₁ α L hL S t - E H z|≤r

def central (o : ℝ) (N : ℕ) (I : Finset ℕ) (τ ε : ℕ → ℝ) (t : ℝ) (H : History a 1) (z : ℕ → ℝ) :=
  centerVal {y | ∃ S, reports D₀ u b₁ α L hL o a N I τ ε H z S ∧ y=readShock D₀ u b₁ α L hL S t}

variable (hx₀ : o≤a.lo) (hv : valid I ε) (hu : ∀ i∈I, 0≤τ i) (ht : t∈Icc 0 (window a))
include hx₀ hv hu ht

theorem estimate (h : test o a N I ε t radius) :
    reliable D₀ u b₁ α L hL o a N I τ ε t radius (central D₀ u b₁ α L hL o N I τ ε t) := by
  intro H z T hT
  unfold central
  refine center_inside ⟨T,hT,rfl⟩ ?_
  rintro _ ⟨S,hS,rfl⟩
  have hf := same D₀ u b₁ α L hL hu hS hT
  have hg := gap_formula D₀ u b₁ α L hL t (by decide : 2≤2) ht (first hv hf)
  rw [hg,abs_mul,abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤64) ht.1)]
  linarith only [universal hx₀ hv ht.1 h hf]

theorem minimax :
    (∃ E, reliable D₀ u b₁ α L hL o a N I τ ε t radius E) ↔ test o a N I ε t radius := by
  refine ⟨?_,fun h => ⟨_,estimate D₀ u b₁ α L hL hx₀ hv hu ht h⟩⟩
  rintro ⟨E,hE⟩ S T hf _
  obtain ⟨H,z,hS,hT⟩ := ambiguous D₀ u b₁ α L hL hu hv hf
  have hg := gap_formula D₀ u b₁ α L hL t (by decide : 2≤2) ht (first hv hf)
  linarith only [hg,(abs_le.mp (hE H z S hS)).2,(abs_le.mp (hE H z T hT)).1]

end Kasumi.Buried.Moment.Sparse
#print axioms Kasumi.Buried.Moment.Sparse.estimate
#print axioms Kasumi.Buried.Moment.Sparse.minimax
