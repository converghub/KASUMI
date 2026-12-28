import ExtraLowerQuota

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
variable {H V : Label h w → ℝ} {A D R T a b : ℝ}

def tip (R a x : ℝ) := max 0 (x-R+a)

/-- A bounded stream function reducing both edge capacities. -/
structure Adjust (H V : Label h w → ℝ) (R T D : ℝ) where
  ψ : Label h w → ℝ
  cap : ∀ p, |ψ p| ≤ D/2
  hor : ∀ y x, |H (y,x) + (ψ (y+1,x)-ψ (y,x))| ≤ R
  ver : ∀ y x, |V (y,x) - (ψ (y,x+1)-ψ (y,x))| ≤ T

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Adjust.hor
#print axioms Kasumi.Grid.Extra.Adjust.ver
