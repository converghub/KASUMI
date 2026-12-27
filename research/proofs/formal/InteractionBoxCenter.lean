import InteractionDiameters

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

variable {S : Set Channels} {v : Channels} (h : OrderedWidths S)

def midChannels (S : Set Channels) : Channels := (midValue S Prod.fst,midValue S Prod.snd)
def misalignment (S : Set Channels) := together (midChannels S)-midValue S together

include h
theorem lower_total : minValue S Prod.fst + minValue S Prod.snd ≤ minValue S together := by
  obtain ⟨u,hu,h₀⟩ := h.sum.low
  rw [←h₀]
  exact add_le_add (h.first.between u hu).1 (h.second.between u hu).1

theorem upper_total : maxValue S together ≤ maxValue S Prod.fst + maxValue S Prod.snd := by
  obtain ⟨u,hu,h₀⟩ := h.sum.high
  rw [←h₀]
  exact add_le_add (h.first.between u hu).2 (h.second.between u hu).2

theorem center_error : |misalignment S| ≤ halfRange S := by
  have h₁ := h.width₁
  have h₂ := h.width₂
  unfold rangeSize at h₁ h₂
  simp only [misalignment,together,midChannels,midValue,halfRange,rangeSize,abs_le]
  constructor <;> linarith only [h₁,h₂,lower_total h,upper_total h]

structure MarginBox (S : Set Channels) (v : Channels) : Prop where
  first : |v.1-(midChannels S).1| ≤ halfRange S
  second : |v.2-(midChannels S).2| ≤ halfRange S
  sum : |together v-midValue S together| ≤ halfRange S
  axis : |misalignment S| ≤ halfRange S

theorem center_margins (hv : v ∈ S) : MarginBox S v :=
  ⟨(mid_change h.first hv).trans (div_le_div_of_nonneg_right h.width₁ (by norm_num)),
   (mid_change h.second hv).trans (div_le_div_of_nonneg_right h.width₂ (by norm_num)),
   mid_change h.sum hv,center_error h⟩

end Kasumi.Interaction
#print axioms Kasumi.Interaction.lower_total
#print axioms Kasumi.Interaction.upper_total
#print axioms Kasumi.Interaction.center_error
#print axioms Kasumi.Interaction.center_margins
