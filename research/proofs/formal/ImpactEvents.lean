import ImpactSew

/-! Each nonzero shock and its lifetime are explicit. The solid
compression, material contacts and expanding waves add no shock heat. -/
noncomputable section
namespace Kasumi.Impact.Window
open Coupled Wedge

variable {S : Stack} (w : Window S)

def events :=
  (-w.start) * S.gas.a.heat S.gas.d +
  w.finish * S.gas.reflectHeat S.liquid.load +
  S.arrive * S.liquid.heat S.water.d +
  (w.finish-S.arrive) * S.water.reflectHeat S.load

theorem at_front (a b : ℝ) (φ : Scalar) :
    w.gas.heat a b φ =
      span a b (path 0 0 (S.gas.tip S.liquid.load)) φ * S.gas.reflectHeat S.liquid.load :=
  S.gas.track_heat _ _ _ _ _ _ _ _ _

theorem in_liquid (S : Stack) (a b : ℝ) (φ : Scalar) :
    (liquid S).heat a b φ =
      span a b (path S.depth S.arrive (S.water.tip S.load)) φ * S.water.reflectHeat S.load :=
  S.water.track_heat _ _ _ _ _ _ _ _ _

theorem localization (φ : Scalar) :
    w.heat φ = span w.start 0 (path 0 0 S.gas.s) φ * S.gas.a.heat S.gas.d +
    (span 0 S.arrive (path 0 0 (S.gas.tip S.liquid.load)) φ +
      span S.arrive w.finish (path 0 0 (S.gas.tip S.liquid.load)) φ) *
      S.gas.reflectHeat S.liquid.load +
    span 0 S.arrive (path 0 0 S.water.s) φ * S.liquid.heat S.water.d +
    span S.arrive w.finish (path S.depth S.arrive (S.water.tip S.load)) φ *
      S.water.reflectHeat S.load := by
  have hg := fun a b => w.at_front a b φ
  have hl := fun a b => in_liquid S a b φ
  simp only [Row.heat] at hg hl
  simp only [heat,each,before,during,after,solid,Row.heat,Row.surfaces,Row.east,hg,hl,
    mul_zero,add_zero,zero_add]
  ring

theorem total_events : w.heat 1 = w.events := by
  rw [w.localization]
  simp only [span_one w.early.le,span_one S.time_pos.le,span_one w.late.le,events]
  ring

theorem events_positive : 0 < w.events := by
  have e (i : Incident) (b : Load) : 0 ≤ i.reflectHeat b := by
    have h : 0 ≤ i.rise b := le_max_left _ _
    have k := i.post.heat_strict.monotoneOn (le_refl (0:ℝ) : (0:ℝ) ∈ Set.Ici 0) h h
    rwa [i.post.heat_zero] at k
  exact add_pos_of_pos_of_nonneg
    (add_pos
      (add_pos_of_pos_of_nonneg
        (mul_pos (neg_pos.mpr w.early) (S.gas.a.heat_pos S.gas.strong))
        (mul_nonneg (S.time_pos.trans w.late).le (e _ _)))
      (mul_pos S.time_pos (S.liquid.heat_pos S.water.strong)))
    (mul_nonneg (sub_nonneg.mpr w.late.le) (e _ _))

theorem thermal_budget (h : S.Oriented) :
    w.finalData .caloric 1 - w.initialData .caloric 1 + w.boundary .caloric 1 -
      w.work 1 = w.events := by
  rw [w.budget .caloric h,Channel.weight,one_mul,w.total_events]
  ring

theorem reflected_gas :
    0 < S.gas.reflectHeat S.liquid.load ↔ S.gas.Z < S.liquid.Z S.gas.d := by
  rw [Incident.heats_iff,Fluid.load_Z]

theorem reflected_liquid :
    0 < S.water.reflectHeat S.load ↔ S.water.Z < Solid.impedance S.solid := by
  rw [Incident.heats_iff,Stack.load,Solid.load_Z]

end Kasumi.Impact.Window
#print axioms Kasumi.Impact.Window.at_front
#print axioms Kasumi.Impact.Window.in_liquid
#print axioms Kasumi.Impact.Window.localization
#print axioms Kasumi.Impact.Window.total_events
#print axioms Kasumi.Impact.Window.events_positive
#print axioms Kasumi.Impact.Window.thermal_budget
#print axioms Kasumi.Impact.Window.reflected_gas
#print axioms Kasumi.Impact.Window.reflected_liquid
