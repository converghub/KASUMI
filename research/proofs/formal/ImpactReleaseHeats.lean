import ImpactReleaseStages

/-! In the expanding branch the reflected jump has no shock heating.
All other shocks retain the same heat measures as in the basic stack. -/
noncomputable section
namespace Kasumi.Impact.Film.Release
open Coupled Wedge

variable (d : Setup) {S : Stack} (w : Window S)

theorem shock_sheet (b i : Bool) (φ : Scalar) (hn : Expanding S) :
    throughout w (fun a e T => (sheet d b i T).heat a e φ) = w.heat φ := by
  rw [throughout,early,heat_waiting,heat_crossing]
  have hz := (S.water.no_source S.load (le_of_lt hn)).2
  have hl := Window.in_liquid S S.arrive w.finish φ
  rw [hz,mul_zero] at hl
  unfold Row.heat at hl
  simp only [Window.heat,Window.each,Window.after,Window.solid,upstream,downstream,moving,sheet,
    Row.heat,Row.surfaces,hl,mul_zero,add_zero,zero_add]

theorem shock_integral (ψ : Bool → Scalar) (hn : Expanding S) :
    throughout w (fun a e => shock d a e ψ) = 2 * both (fun b => w.heat (ψ b)) := by
  have m := fun b i => shock_sheet d w b i (ψ b) hn
  unfold throughout early at m
  simp only [throughout,early,shock,four,both]
  linear_combination m false false + m false true + m true false + m true true

theorem shock_total (hn : Expanding S) :
    throughout w (fun a e => shock d a e ones) = 4*w.events := by
  rw [shock_integral d w ones hn]
  simp only [both,ones,w.total_events]
  ring

end Kasumi.Impact.Film.Release
#print axioms Kasumi.Impact.Film.Release.shock_sheet
#print axioms Kasumi.Impact.Film.Release.shock_integral
#print axioms Kasumi.Impact.Film.Release.shock_total
