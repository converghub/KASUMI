import GrainExchangeKrylov

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

open Module ExactCG FullKrylov
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  (M : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (T : E →ₗ[ℝ] E) (b x : E)

/-! Adding a scalar resistance does not change the generated spaces
when the residual is fixed. This matters for a family of implicit drag
strengths started at zero. -/

def shifted (t : ℝ) := T + t • LinearMap.id
theorem shifted_apply (t : ℝ) (r : E) : shifted T t r = T r + t • r := rfl

theorem shift_inclusion (t : ℝ) (r : E) (n : ℕ) :
    space (shifted T t) r n ≤ space T r n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [space]
    refine sup_le ?_ ?_
    · exact le_sup_left
    · rintro _ ⟨z,hz,rfl⟩
      have h := ih hz
      have ht : T z ∈ space T r (n+1) :=
        Submodule.mem_sup_right (Submodule.mem_map_of_mem h)
      exact (space T r (n+1)).add_mem ht ((space T r (n+1)).smul_mem t (growing _ _ _ h))

theorem shift_spaces (t : ℝ) (r : E) (n : ℕ) :
    space (shifted T t) r n = space T r n := by
  have hh : shifted (shifted T t) (-t) = T := by simp [shifted]
  have h := shift_inclusion (shifted T t) (-t) r n
  rw [hh] at h
  exact le_antisymm (shift_inclusion _ _ _ _) h

theorem shift_grade (t : ℝ) (r : E) : grade (shifted T t) r = grade T r := by
  rw [grade,cyclic,shift_spaces]
  rfl

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.shifted_apply
#print axioms Kasumi.GrainExchange.shift_inclusion
#print axioms Kasumi.GrainExchange.shift_spaces
#print axioms Kasumi.GrainExchange.shift_grade
