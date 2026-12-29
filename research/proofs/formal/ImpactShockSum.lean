import ImpactInteract

/-! Shock heat is unchanged by the transverse dissipative mechanisms.
This is an equality of tested sources, including both reflected waves. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Wedge

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) (φ : Scalar)

theorem heat_waiting :
    (sheet d b i (waiting w)).heat w.start 0 φ = w.before.heat w.start 0 φ := rfl

theorem heat_crossing :
    (sheet d b i (crossing w)).heat 0 S.arrive φ = w.during.heat 0 S.arrive φ := rfl

theorem heat_return (S : Stack) (a e : ℝ) (h : Nonexpanding S) :
    (sheet d b i (returnFlow S)).heat a e φ = (Window.liquid S).heat a e φ := by
  rw [Window.in_liquid,returnFlow]
  split
  · rename_i hn
    rw [(S.water.no_source S.load hn.le).2,mul_zero]
    rfl
  rw [Incident.tip,if_neg (not_lt.mpr h)]
  simp only [sheet,Row.heat,Row.surfaces,Row.east,reverseLine,zero_add]

theorem heat_coupled (h : Nonexpanding S) :
    (sheet d b i (coupled w)).heat S.arrive w.finish φ =
      w.after.heat S.arrive w.finish φ := by
  have hl := heat_return d b i φ S S.arrive w.finish h
  unfold Row.heat at hl
  simp only [coupled,moving,sheet,Window.after,Window.solid,Row.heat,Row.surfaces,hl,
    mul_zero,add_zero]

theorem sheet_total (h : Nonexpanding S) :
    timeline w (fun a e T => (sheet d b i T).heat a e φ) = w.heat φ := by
  rw [timeline,heat_waiting,heat_crossing,heat_coupled d w b i φ h]
  rfl

theorem shock_integral (ψ : Bool → Scalar) (h : Nonexpanding S) :
    timeline w (fun a e => shock d a e ψ) = 2 * both (fun b => w.heat (ψ b)) := by
  have m := fun b i => sheet_total d w b i (ψ b) h
  unfold timeline at m
  simp only [timeline,shock,four,both]
  linear_combination m false false + m false true + m true false + m true true

theorem shock_total (h : Nonexpanding S) :
    timeline w (fun a e => shock d a e ones) = 4*w.events := by
  rw [shock_integral d w ones h]
  simp only [both,ones,w.total_events]
  ring

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.heat_waiting
#print axioms Kasumi.Impact.Film.heat_crossing
#print axioms Kasumi.Impact.Film.heat_return
#print axioms Kasumi.Impact.Film.heat_coupled
#print axioms Kasumi.Impact.Film.sheet_total
#print axioms Kasumi.Impact.Film.shock_integral
#print axioms Kasumi.Impact.Film.shock_total
