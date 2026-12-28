import Oracle
import Mathlib.Tactic.Ring

/-! Integrated errors on internal faces of a closed finite-volume mesh.
Each face is stored once. Positive flux is from src to dst. -/
noncomputable section
namespace Kasumi

structure Net (V E : Type) where
  src : E → V
  dst : E → V
  cap : E → ℝ
  nonneg : ∀ e, 0 ≤ cap e

variable {V E : Type} [DecidableEq V] [Fintype E]

def Fits (G : Net V E) (f : E → ℝ) : Prop := ∀ e, |f e| ≤ G.cap e

def div (G : Net V E) (f : E → ℝ) (v : V) : ℝ :=
  ∑ e, ((if G.src e = v then f e else 0) - (if G.dst e = v then f e else 0))

def total (A : Finset V) (r : V → ℝ) : ℝ := ∑ v ∈ A, r v

def cut (G : Net V E) (B : Finset V) : ℝ :=
  ∑ e, if (G.src e ∈ B ↔ G.dst e ∈ B) then 0 else G.cap e

def diff (A B : Finset V) := (A \ B) ∪ (B \ A)

def price (G : Net V E) (A B : Finset V) (err : V → ℝ) : ℝ :=
  cut G B + ∑ i ∈ diff A B, err i

theorem mem_diff {A B : Finset V} {i : V} :
    i ∈ diff A B ↔ (i ∈ A ∧ i ∉ B) ∨ (i ∈ B ∧ i ∉ A) := by
  simp [diff]

theorem divergence_sum (G : Net V E) (f : E → ℝ) (A : Finset V) :
    total A (div G f) = ∑ e,
      ((if G.src e ∈ A then f e else 0) - (if G.dst e ∈ A then f e else 0)) := by
  unfold total div
  rw [Finset.sum_comm]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq]

end Kasumi
