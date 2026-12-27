import InteractionCompatible
import InteractionExtremes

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

variable (s : Instant a) {N : ℕ} {v w c : Channels} {b : ℝ}

structure OrderedWidths (S : Set Channels) : Prop where
  first : Extremes S Prod.fst
  second : Extremes S Prod.snd
  sum : Extremes S together
  width₁ : rangeSize S Prod.fst ≤ rangeSize S together
  width₂ : rangeSize S Prod.snd ≤ rangeSize S together

theorem directional_widths (h : (supported s N c b).Nonempty) :
    OrderedWidths (supported s N c b) := by
  let S := supported s N c b
  have h₁ : Extremes S Prod.fst := extrema (compact_support s N c b) h continuous_fst
  have h₂ : Extremes S Prod.snd := extrema (compact_support s N c b) h continuous_snd
  have h₃ : Extremes S together := extrema (compact_support s N c b) h total_continuous
  refine ⟨h₁,h₂,h₃,?_,?_⟩
  · obtain ⟨v,hv,ev⟩ := h₁.low
    obtain ⟨w,hw,ew⟩ := h₁.high
    change maxValue S Prod.fst-minValue S Prod.fst ≤ rangeSize S together
    rw [←ev,←ew]
    rcases le_total v.2 w.2 with he|he
    · apply le_trans _ (maximum_change h₃ hv hw)
      unfold together;linarith only [he]
    have hx := (h₁.between w hw).1
    rw [←ev] at hx
    obtain ⟨y,hly,hhy⟩ := (supported_axes s hv hw hx he).1
    simpa only [together,add_sub_add_right_eq_sub] using maximum_change h₃ hly hhy
  obtain ⟨v,hv,ev⟩ := h₂.low
  obtain ⟨w,hw,ew⟩ := h₂.high
  change maxValue S Prod.snd-minValue S Prod.snd ≤ rangeSize S together
  rw [←ev,←ew]
  rcases le_total v.1 w.1 with he|he
  · apply le_trans _ (maximum_change h₃ hv hw)
    unfold together;linarith only [he]
  have hy := (h₂.between w hw).1
  rw [←ev] at hy
  obtain ⟨x,hxh,hxl⟩ := (supported_axes s hw hv he hy).2
  simpa only [together,add_sub_add_left_eq_sub] using maximum_change h₃ hxl hxh

end Kasumi.Interaction
#print axioms Kasumi.Interaction.directional_widths
