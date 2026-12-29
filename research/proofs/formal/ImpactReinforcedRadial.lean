import ImpactReinforcedFrobenius
import ImpactReinforcedMaterial

/-! A smooth radial multiplier on deformation space. Its plateau
contains the closed compression and shear window, and it is zero outside
a compact set. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open scoped ContDiff

def amplitude (R y x : ℝ) := y * (1 - Real.smoothTransition (x - R))

theorem amplitude_smooth (R y : ℝ) : ContDiff ℝ ∞ (amplitude R y) :=
  contDiff_const.mul (contDiff_const.sub
    ((Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_id.sub contDiff_const)))

def radial (R y : ℝ) :=
  compose (amplitude R y) ((amplitude_smooth R y).differentiable (by simp)) frobenius

theorem radial_physical (R : ℝ) {y : ℝ} (hy : 0 < y) : Physical (radial R y) :=
  physical_compose (amplitude_smooth R y)
    (fun _ _ => mul_nonneg hy.le (sub_nonneg.mpr (Real.smoothTransition.le_one _)))
    frobenius_physical

theorem radial_off (R y : ℝ) (F : Mat) (hf : F ∉ {X | frobenius.W X ≤ R+1}) :
    (radial R y).W F = 0 := by
  have h : R+1 < frobenius.W F := not_le.mp hf
  change amplitude R y (frobenius.W F) = 0
  rw [amplitude,Real.smoothTransition.one_of_one_le (by linarith),sub_self,mul_zero]

theorem radial_flat (R y : ℝ) {F : Mat} (hf : frobenius.W F < R) :
    (radial R y).W =ᶠ[𝓝 F] fun _ => y := by
  filter_upwards [frobenius_physical.smooth.continuous.continuousAt.eventually
    (gt_mem_nhds hf)] with X hx
  change amplitude R y (frobenius.W X) = y
  rw [amplitude,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx.le),sub_zero,mul_one]

variable (r : Rail.Rig)

def radius := 4 + (Rail.Armour.maxAngle r.d)^2

theorem interior_tilt {J G : ℝ} (hJ : 0 < J) (hu : J ≤ 1)
    (hg : |G| ≤ Rail.Armour.maxAngle r.d) :
    frobenius.W (Rail.tilt J G) < radius r := by
  rw [frobenius_tilt,radius]
  linarith only [pow_le_pow_left₀ hJ.le hu 2,Rail.Armour.shear_square hg]

theorem material_smooth (w : ℝ) : ContDiff ℝ ∞ (material r w).W := by
  have he : (material r w).W = fun F =>
      Rail.store r.d.k F + w * (discrepancy r.d.k).W F :=
    funext (Rail.Armour.energy_affine w r.d.k)
  rw [he]
  exact (contDiff_const.mul ((gram_smooth 1 2).pow 2)).add
    (contDiff_const.mul (discrepancy_physical r.d.stiffness).smooth)

theorem material_physical {w : ℝ} (hw : weight r ≤ w) : Physical (material r w) :=
  ⟨material_smooth r w,objective r w,nonnegative r w hw⟩

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.amplitude_smooth
#print axioms Kasumi.Impact.Atlas.Reinforced.radial_physical
#print axioms Kasumi.Impact.Atlas.Reinforced.radial_off
#print axioms Kasumi.Impact.Atlas.Reinforced.radial_flat
#print axioms Kasumi.Impact.Atlas.Reinforced.interior_tilt
#print axioms Kasumi.Impact.Atlas.Reinforced.material_smooth
#print axioms Kasumi.Impact.Atlas.Reinforced.material_physical
