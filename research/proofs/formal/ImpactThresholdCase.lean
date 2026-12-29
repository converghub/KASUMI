import ImpactThresholdCaseEnds
import ImpactQuadraticBetween

/-! Exact energy and heat intervals for a one-bit thermometer. Every interior point is realized. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Thermometer
open Quadratic Set

variable {h u q : ℝ}

theorem solved (hh : 3 ≤ h) (hd : 0 < delta h) :
    Solved (sensor 1 1 0 0 h A)
      (28-3*h/2-3*Real.sqrt (delta h)) (28-3*h/2+3*Real.sqrt (delta h)) := by
  have hs := Real.sqrt_pos.mpr hd
  have hr := stationary hh (Real.sq_sqrt hd.le)
  have hl := stationary hh (x := -Real.sqrt (delta h)) (by rw [neg_sq,Real.sq_sqrt hd.le])
  rw [mul_neg,←sub_eq_add_neg] at hl
  exact between one_pos (by linarith) hl hr
    (by rw [signed_mass]; linarith) (by rw [signed_mass]; linarith)

theorem strict_iff (hh : 3 ≤ h) :
    Strict (sensor 1 1 0 0 h A) u ↔ 0 < delta h ∧
      u ∈ Ioo (28-3*h/2-3*Real.sqrt (delta h)) (28-3*h/2+3*Real.sqrt (delta h)) := by
  constructor
  · intro hu
    have hd := strict_delta hh hu
    exact ⟨hd,((solved hh hd).interior u).mp hu⟩
  exact fun ⟨hd,hu⟩ => ((solved hh hd).interior u).mpr hu

theorem energy_iff (hh : 3 ≤ h) :
    (∃ F, models h F ∧ F (pair 1 0) = u) ↔ h < critical ∧
      u ∈ Ioo (28-3*h/2-3*Real.sqrt (delta h)) (28-3*h/2+3*Real.sqrt (delta h)) := by
  rw [models_iff (by linarith),strict_iff hh,delta_pos hh]

theorem heat_iff (hh : 3 ≤ h) :
    (∃ F, models h F ∧ dissipation A false true F = q) ↔ h < critical ∧
      q ∈ Ioo (36+3*h/2-3*Real.sqrt (delta h)) (36+3*h/2+3*Real.sqrt (delta h)) := by
  constructor
  · rintro ⟨F,hF,rfl⟩
    obtain ⟨hd,h1,h2⟩ := (energy_iff hh).mp ⟨F,hF,rfl⟩
    rw [heat_eq hF.2.1]
    exact ⟨hd,by linarith,by linarith⟩
  rintro ⟨hd,h1,h2⟩
  obtain ⟨F,hF,he⟩ := (energy_iff hh (u := 64-q)).mpr ⟨hd,by linarith,by linarith⟩
  exact ⟨F,hF,by rw [heat_eq hF.2.1,he,sub_sub_cancel]⟩

theorem models_exist (hh : 3 ≤ h) : (∃ F, models h F) ↔ h < critical := by
  constructor
  · rintro ⟨F,hF⟩
    exact ((energy_iff hh).mp ⟨F,hF,rfl⟩).1
  intro hc
  have hp := Real.sqrt_pos.mpr ((delta_pos hh).mpr hc)
  obtain ⟨F,hF,_⟩ := (energy_iff hh (u := 28-3*h/2)).mpr ⟨hc,by linarith,by linarith⟩
  exact ⟨F,hF⟩

theorem impossible (hc : critical ≤ h) : ¬ ∃ F, models h F :=
  mt (models_exist (critical_gt.le.trans hc)).mp (not_lt.mpr hc)

theorem heat_risk (hh : 3 ≤ h) (hc : h < critical) (y r : ℝ) :
    (∀ F, models h F → |dissipation A false true F-y| ≤ r) ↔
      |y-(36+3*h/2)| + 3*Real.sqrt (delta h) ≤ r := by
  have hp := Real.sqrt_pos.mpr ((delta_pos hh).mpr hc)
  have hs := Interface.Germ.open_minimax
    (by linarith : 36+3*h/2-3*Real.sqrt (delta h) < 36+3*h/2+3*Real.sqrt (delta h)) y r
  rw [show (36+3*h/2-3*Real.sqrt (delta h)+(36+3*h/2+3*Real.sqrt (delta h)))/2 =
    36+3*h/2 by ring,
    show (36+3*h/2+3*Real.sqrt (delta h)-(36+3*h/2-3*Real.sqrt (delta h)))/2 =
    3*Real.sqrt (delta h) by ring] at hs
  rw [←hs]
  constructor
  · intro he q hq
    obtain ⟨F,hF,rfl⟩ := (heat_iff hh).mpr ⟨hc,hq⟩
    exact he F hF
  exact fun he F hF => he _ ((heat_iff hh).mp ⟨F,hF,rfl⟩).2

end Kasumi.Impact.Envelope.Thermometer
#print axioms Kasumi.Impact.Envelope.Thermometer.solved
#print axioms Kasumi.Impact.Envelope.Thermometer.strict_iff
#print axioms Kasumi.Impact.Envelope.Thermometer.energy_iff
#print axioms Kasumi.Impact.Envelope.Thermometer.heat_iff
#print axioms Kasumi.Impact.Envelope.Thermometer.models_exist
#print axioms Kasumi.Impact.Envelope.Thermometer.impossible
#print axioms Kasumi.Impact.Envelope.Thermometer.heat_risk
