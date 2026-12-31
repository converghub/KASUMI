import ImpactDiffuseFrontShearCertificate

/-!
A certified calibration anchor inside the compression isochore. At the boundary of the
protected region the temperature equals the actual temperature jump. Only a short entropy
interval remains uncertain. All constants below are uniform over all incident Mach numbers
greater than one.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Real

variable (D : Regime) (y : ℝ)

def isochore (s : ℝ) := Envelope.pair D.r⁻¹ s
def stopEntropy := log (D.scale*(1/8))
def anchor := isochore D (stopEntropy D)
def width := stopEntropy D - ent D false y
def fraction := 8*DiffuseFront.upstream y

theorem fraction_range : 1/4 < fraction y ∧ fraction y < 1/2 := by
  unfold fraction
  constructor <;> linarith only [(bounds y).1,(bounds y).2]

theorem fraction_pos : 0 < fraction y := (by norm_num : (0:ℝ) < 1/4).trans (fraction_range y).1

theorem incoming_temperature :
    D.B * temp D false y = D.gain * fraction y := by
  rw [←D.scaled,temp,fraction]
  norm_num
  ring

theorem anchor_temperature : D.B * exp (stopEntropy D) = D.gain := by
  rw [stopEntropy,exp_log (mul_pos D.scale_pos (by norm_num)),D.scaled]

theorem anchor_occupied : anchor D ∈ occupied D := by
  change 2*D.k*(1-D.r⁻¹)^3 ≤ D.B*exp (stopEntropy D)*(D.r⁻¹)^2
  rw [mixed_threshold,anchor_temperature,D.scaled]

theorem width_log : width D y = -log (fraction y) := by
  have he : temp D false y = (D.scale*(1/8))*fraction y := by
    simp only [temp,Bool.false_eq_true,if_false,add_zero,fraction]
    ring
  rw [width,stopEntropy,ent,he,log_mul (mul_pos D.scale_pos (by norm_num)).ne'
    (fraction_pos y).ne',sub_add_cancel_left]

theorem width_bounds : log 2 < width D y ∧ width D y < log 4 := by
  rw [width_log,←log_inv]
  have hv := fraction_pos y
  constructor
  · apply log_lt_log (by norm_num)
    rw [lt_inv_comm₀ (by norm_num) hv]
    simpa only [one_div] using (fraction_range y).2
  apply log_lt_log (inv_pos.mpr hv)
  rw [inv_lt_comm₀ hv (by norm_num)]
  simpa only [one_div] using (fraction_range y).1

theorem width_pos : 0 < width D y := (log_pos (by norm_num)).trans (width_bounds D y).1

theorem mixed_anchor :
    energy D (anchor D) - energy D (hiddenState D y) = D.gain * (1 - fraction y) := by
  simp only [energy,anchor,isochore,hiddenState,Envelope.fst,Envelope.snd,
    anchor_temperature,exp_ent,incoming_temperature]
  ring

theorem calibrated_anchor {G : Plane → ℝ} (hg : Common D.toMedium G) :
    G (anchor D) = energy D (anchor D) ∧ tval G (anchor D) = D.gain := by
  have he : G =ᶠ[𝓝 (anchor D)] energy D :=
    (hg D rfl ⟨rest,rest⟩).unsheared.accounts.1.1.traces _ (anchor_occupied D)
  refine ⟨he.eq_of_nhds,?_⟩
  rw [tval,he.fderiv_eq,DiffuseFront.gradient D _ _ (inv_pos.mpr D.r_pos)]
  simp [DiffuseFront.slope,anchor,isochore,Envelope.fst,Envelope.snd,anchor_temperature]

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.fraction_range
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.fraction_pos
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.incoming_temperature
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.anchor_temperature
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.anchor_occupied
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.width_log
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.width_bounds
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.width_pos
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.mixed_anchor
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.calibrated_anchor
