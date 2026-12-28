import DeepFloorLimits

noncomputable section
namespace Kasumi.Grid.Deep.Tide
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Cert


theorem join_tests {f : ℕ → Bool} {i l : ℕ} (hi : every f i = true)
    (hl : every (fun j => f (i+j)) l = true) : every f (i+l) = true := by
  induction l with
  | zero => exact hi
  | succ l ih =>
    rw [every,Bool.and_eq_true] at hl
    rw [Nat.add_succ,every,Bool.and_eq_true]
    exact ⟨hl.1,ih hl.2⟩

end Kasumi.Grid.Deep.Tide
#print axioms Kasumi.Grid.Deep.Tide.join_tests
