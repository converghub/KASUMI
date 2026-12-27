import BuriedWeakCell

/-! A finite tiling in laboratory coordinates. At a common face select the tile on its left. The first endpoint receives the known exterior sample. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried MeasureTheory
variable (ξ D t : ℝ)

def boundary (n : ℕ) := ξ+4*n+D*t

def assemble : (n : ℕ) → (Fin n → ℝ → Sample) → ℝ → Sample
  | 0, _, _ => ⟨ambient (-1),(-1)*2⟩
  | n+1, build, X =>
    if X ≤ boundary ξ D t n then assemble n (fun k => build k.castSucc) X
    else build (Fin.last n) X

theorem first_boundary : boundary ξ D t 0 = ξ+D*t := by simp [boundary]
theorem next_boundary (n : ℕ) : boundary ξ D t (n+1) = boundary ξ D t n + 4 := by
  unfold boundary
  push_cast
  ring

theorem edge_left (n : ℕ) : site ξ n+D*t-2 = boundary ξ D t n := by
  unfold boundary site
  ring
theorem edge_right (n : ℕ) : site ξ n+D*t+2 = boundary ξ D t (n+1) := by
  rw [next_boundary]
  unfold boundary site
  ring

theorem assemble_global {n : ℕ} (F : Fin n → ℝ → Sample) (X : ℝ)
    (hf : ∀ k, Global (F k X).field) : Global (assemble ξ D t n F X).field := by
  induction n with
  | zero => exact global_ambient (-1)
  | succ n ih =>
    rw [assemble]
    split
    · exact ih _ fun k => hf k.castSucc
    exact hf (Fin.last n)

theorem assemble_integral (f : Kernel) {n : ℕ} (F : Fin n → ℝ → Sample) (G : Fin n → ℝ)
    (hg : ∀ k, IntegralAt (fun X => evaluate f t X (F k X))
      (boundary ξ D t k.val) (boundary ξ D t (k.val+1)) (G k)) :
    IntegralAt (fun X => evaluate f t X (assemble ξ D t n F X))
    (ξ+D*t) (boundary ξ D t n) (∑ k, G k) := by
  induction n with
  | zero =>
    rw [first_boundary]
    exact ⟨IntervalIntegrable.refl, by simp⟩
  | succ n ih =>
    have h₁ : ξ+D*t ≤ boundary ξ D t n := by
      unfold boundary
      have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
      linarith
    have h₂ : boundary ξ D t n ≤ boundary ξ D t (n+1) := by
      rw [next_boundary]
      linarith
    have hl := ih (fun k => F k.castSucc) (fun k => G k.castSucc) (fun k => hg k.castSucc)
    rw [Fin.sum_univ_castSucc G]
    exact bridge (evaluate f t) h₁ h₂ hl (hg (Fin.last n))

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.first_boundary
#print axioms Kasumi.BuriedWeak.next_boundary
#print axioms Kasumi.BuriedWeak.edge_left
#print axioms Kasumi.BuriedWeak.edge_right
#print axioms Kasumi.BuriedWeak.assemble_global
#print axioms Kasumi.BuriedWeak.assemble_integral
