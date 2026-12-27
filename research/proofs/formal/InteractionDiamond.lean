import InteractionClipping

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}

def contrast (v : Channels) := v.1-v.2

theorem taxicab (x y : ℝ) : |x|+|y| = max |x+y| |x-y| := by
  apply le_antisymm
  · rcases le_total x 0 with a|a <;> rcases le_total y 0 with b|b
    · rw [abs_of_nonpos a,abs_of_nonpos b]
      exact le_max_of_le_left (by linarith only [neg_le_abs (x+y)])
    · rw [abs_of_nonpos a,abs_of_nonneg b]
      exact le_max_of_le_right (by linarith only [neg_le_abs (x-y)])
    · rw [abs_of_nonneg a,abs_of_nonpos b]
      exact le_max_of_le_right (by linarith only [le_abs_self (x-y)])
    rw [abs_of_nonneg a,abs_of_nonneg b]
    exact le_max_of_le_left (le_abs_self _)
  exact max_le (abs_add_le ..) (abs_sub ..)

theorem diamond (v w : Channels) :
    gap₁ v w = max |together v-together w| |contrast v-contrast w| := by
  rw [gap₁,taxicab,together,together,contrast,contrast,add_sub_add_comm]
  congr 2
  ring

theorem inside_diamond (c v : Channels) (e : ℝ) :
    gap₁ c v ≤ e ↔
    together v ∈ Icc (together c-e) (together c+e) ∧
    contrast v ∈ Icc (contrast c-e) (contrast c+e) := by
  rw [diamond,max_le_iff,abs_le,abs_le]
  simp only [mem_Icc]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;> refine ⟨⟨?_,?_⟩,?_,?_⟩ <;>
    linarith only [h₁,h₂,h₃,h₄]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.taxicab
#print axioms Kasumi.Interaction.diamond
#print axioms Kasumi.Interaction.inside_diamond
