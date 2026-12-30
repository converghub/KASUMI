import ImpactRailEntropy

/-! The common density and temperature label cancel from the sign test.
The remaining through flux per unit density is strictly positive even at
perfect thermal contact. A finite interfacial conductance cannot model it. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled
open Film (sign)

def through (d : Drive) (i : Bool) (t : ℝ) :=
  d.ν * d.α^2 / 3 + (1 - sign i * d.ξ) * drift d t ^ 2

theorem through_pos (d : Drive) (i : Bool) (t : ℝ) : 0 < through d i t :=
  add_pos (div_pos (mul_pos d.viscosity (sq_pos_of_pos d.shear)) (by norm_num))
    (production_pos d i ![t,0,1,0])

variable (r : Rig) (i j : Bool) (x : X)

theorem slip_left_flux (hy : x 2 = 1) :
    ((layers r false j).phase i).q x 1 = density r j * through r.d i (x 0) := by
  change (phase r false j).ρ * exported r.d false i x = _
  rw [phase_density]
  simp [exported,visc,modulus,offset,hy,production,through]

theorem slip_left_pos (hy : x 2 = 1) : 0 < ((layers r false j).phase i).q x 1 := by
  rw [slip_left_flux r i j x hy]
  exact mul_pos (density_pos r j) (through_pos _ _ _)

theorem slip_finite_obstruction (hy : x 2 = 1)
    (he : ((layers r false j).phase i).θ x ≤ ((layers r true j).phase i).θ x)
    (B : Interface.Boundary) :
    ¬Interface.Slide B ((layers r false j).phase i) ((layers r true j).phase i) x transverse 0 := by
  intro h
  have hf := h.heatL
  rw [component,Interface.transfer] at hf
  apply not_le.mpr (slip_left_pos r i j x hy)
  rw [hf]
  exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos B.conduction
    (sub_nonpos.mpr he)).trans (mul_nonneg B.left (Interface.slide_heat h).2))

def slipMargin (t : ℝ) :=
  r.d.ν * r.d.α * r.d.V * temperature (phase r false j) -
    through r.d i t * (temperature (phase r true j) - temperature (phase r false j))

theorem slip_entropy_scale (hy : x 2 = 1) :
    slipEntropy r i j x *
      (temperature (phase r false j) * temperature (phase r true j) * factor i x) =
    density r j * slipMargin r i j (x 0) := by
  have hl := temperature_pos (phase r false j)
  have hr := temperature_pos (phase r true j)
  have hf := factor_pos i x (hy.trans_lt one_lt_two)
  rw [slipEntropy,Interface.entropyFlux,Interface.entropyFlux,component,component,
    sub_eq_iff_eq_add.mp (slip_heat_jump r i j x hy),slip_left_flux r i j x hy]
  simp only [layers,pair,body,frictionHeat,slipMargin]
  field_simp
  ring

theorem slip_margin_iff (hy : x 2 = 1) :
    0 ≤ slipEntropy r i j x ↔ 0 ≤ slipMargin r i j (x 0) := by
  have hp := mul_pos (mul_pos (temperature_pos (phase r false j))
    (temperature_pos (phase r true j))) (factor_pos i x (hy.trans_lt one_lt_two))
  rw [←mul_nonneg_iff_of_pos_right hp,slip_entropy_scale r i j x hy,
    mul_nonneg_iff_of_pos_left (density_pos r j)]

theorem slip_margin_strict (hy : x 2 = 1) :
    0 < slipEntropy r i j x ↔ 0 < slipMargin r i j (x 0) := by
  have hp := mul_pos (mul_pos (temperature_pos (phase r false j))
    (temperature_pos (phase r true j))) (factor_pos i x (hy.trans_lt one_lt_two))
  rw [←mul_pos_iff_of_pos_right hp,slip_entropy_scale r i j x hy,
    mul_pos_iff_of_pos_left (density_pos r j)]

theorem slip_entropy_ordered (hy : x 2 = 1)
    (he : temperature (phase r true j) ≤ temperature (phase r false j)) :
    0 < slipEntropy r i j x := by
  rw [slip_margin_strict r i j x hy,slipMargin,sub_pos]
  exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (through_pos _ _ _).le
    (sub_nonpos.mpr he)) (mul_pos (mul_pos (mul_pos r.d.viscosity r.d.shear)
      r.d.slip) (temperature_pos _))

theorem slip_entropy_threshold (hy : x 2 = 1) :
    0 ≤ slipEntropy r i j x ↔
      through r.d i (x 0) * (temperature (phase r true j) - temperature (phase r false j)) /
        (r.d.ν * r.d.α * temperature (phase r false j)) ≤ r.d.V := by
  rw [slip_margin_iff r i j x hy,slipMargin,sub_nonneg,
    div_le_iff₀ (mul_pos (mul_pos r.d.viscosity r.d.shear) (temperature_pos _))]
  ring_nf

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.through_pos
#print axioms Kasumi.Impact.Atlas.Rail.slip_left_flux
#print axioms Kasumi.Impact.Atlas.Rail.slip_left_pos
#print axioms Kasumi.Impact.Atlas.Rail.slip_finite_obstruction
#print axioms Kasumi.Impact.Atlas.Rail.slip_entropy_scale
#print axioms Kasumi.Impact.Atlas.Rail.slip_margin_iff
#print axioms Kasumi.Impact.Atlas.Rail.slip_margin_strict
#print axioms Kasumi.Impact.Atlas.Rail.slip_entropy_ordered
#print axioms Kasumi.Impact.Atlas.Rail.slip_entropy_threshold
