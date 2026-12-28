import LargeLowerSlice
import TailMGF

/-! Exponential weights at a fixed cardinality. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset

namespace Tilt
open Real
variable {I : Type} [DecidableEq I]

def wt (f : I → ℝ) (A : Finset I) := exp (∑ j ∈ A, f j)
def Z (U : Finset I) (p : ℕ) (f : I → ℝ) := mass U p (wt f)

omit [DecidableEq I] in
theorem pos (f : I → ℝ) (A : Finset I) : 0 < wt f A := exp_pos _

omit [DecidableEq I] in
theorem nonneg (U : Finset I) (p : ℕ) (f : I → ℝ) : 0 ≤ Z U p f :=
  sum_nonneg fun _ _ => (pos _ _).le

theorem add (U : Finset I) {i : I} (hi : i ∉ U) (p : ℕ) (f : I → ℝ) :
    Z (insert i U) (p+1) f = Z U (p+1) f + exp (f i) * Z U p f := by
  rw [Z,mass_insert U hi]
  unfold Z mass
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro A h
  have hn : i ∉ A := fun ha => hi ((mem_powersetCard.mp h).1 ha)
  simp only [wt,sum_insert hn,exp_add]

omit [DecidableEq I] in
theorem vanish (U : Finset I) (p : ℕ) {f g : I → ℝ} (he : ∀ k ∈ U, f k = g k) :
    Z U p f = Z U p g := by
  exact sum_congr rfl fun A hA =>
    congrArg Real.exp (sum_congr rfl fun k hk => he k ((mem_powersetCard.mp hA).1 hk))

end Tilt

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Tilt.add
