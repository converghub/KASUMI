import ExtraLowerTangent

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
open Band
variable {R t d : ℝ}

namespace Cup

theorem scaled (ht : 0 < t) (R x : ℝ) :
    tip R (1/t) x = 1/t*max 0 (1+(t*x-t*R)) := by
  rw [tip,mul_max_of_nonneg _ _ (show 0 ≤ 1/t by positivity),mul_zero]
  congr 1
  field_simp
  ring

end Cup

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Cup.scaled
