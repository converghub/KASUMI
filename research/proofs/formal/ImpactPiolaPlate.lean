import ImpactPiolaJump
import ImpactPlate

/-! The sheared finite-strain plate. The two velocity states can be
chosen independently below the wave speed. Their normal Piola fluxes
agree at that speed even as the longitudinal stretch jumps. -/
noncomputable section
namespace Kasumi.Impact.Piola
open Coupled Film Finset

variable (d : Setup) (a : Solid.Material) (v : ℝ) (b : Bool)

theorem plate_column_smooth (A : Axis) (k : Slot) :
    ContDiff ℝ 1 (column (plate d a v b) A k) := by
  cases k using Fin.cases with
  | zero => exact contDiff_const (c := (0 : ℝ))
  | succ j =>
    exact (contDiff_const (c := a.ρ / Solid.stretchRatio a v)).mul
      (plate_deformation_smooth d a v b j A)

theorem plate_evolution_smooth (i A : Axis) (k : Slot) :
    ContDiff ℝ 1 (evolution (plate d a v b) i A k) := by
  have hm : ContDiff ℝ 1 (mass (plate d a v b) k) := plate_smooth d a v b .density k
  exact (hm.mul (plate_deformation_smooth d a v b i A)).sub
    ((plate_column_smooth d a v b A k).mul (plate_velocity_smooth d a v b i))

theorem plate_constraint (A : Axis) (z : X) :
    divergence (column (plate d a v b) A) z = 0 := by
  rw [column_divergence]
  refine sum_eq_zero fun j _ => plate_stationary
    ((plate_column_smooth d a v b A j.succ).differentiable le_rfl z) ?_
  intro s
  simp [column,plate,ray,basis,Pi.single_apply]

theorem plate_lip_column (A : Axis) (k : Slot) (z : X) :
    column (plate d a v false) A k (lip false z) =
      column (plate d a v true) A k (lip true z) := rfl

theorem plate_lip_evolution (i A : Axis) (k : Slot) (z : X) :
    evolution (plate d a v false) i A k (lip false z) =
      evolution (plate d a v true) i A k (lip true z) := by
  simp only [evolution,plate_lip_column,mass,plate,lip_eq]
  rfl

variable {v u : ℝ} (hv : v < a.c)
include hv

theorem plate_conservative (i A : Axis) (z : X) :
    divergence (evolution (plate d a v b) i A) z = 0 :=
  conservative (plate_equations d a hv b z) A (plate_constraint d a v b A z) i

theorem plate_normal (D : ℝ) (z : X) (A : Axis) :
    through (column (plate d a v b) A) D z = a.ρ * axis A := by
  rw [column_through]
  fin_cases A <;> simp [plate,distortion,axis,div_mul_cancel₀ _ (Solid.ratio_pos a hv).ne']

theorem plate_material (z : X) (i A : Axis) :
    through (evolution (plate d a v b) i A) v z =
      -(a.ρ * axis A) * axial v (d.rate * y b z) i := by
  rw [evolution_through,plate_normal d a b hv,mass_flux]
  change _ * (v-v) * _ - _ = _
  rw [sub_self,mul_zero,zero_mul,zero_sub,neg_mul]
  rfl

theorem plate_rank (z : X) (A : Axis) :
    RankOne (plate d a v b) (plate d a u b) axis a.c z A := by
  intro i
  rw [axial_flux,plate_mass_flux d a hv,axial_flux,plate_normal d a b hv]
  fin_cases A <;> fin_cases i <;> simp [plate,distortion,axis,axial]
  unfold Solid.stretchRatio Solid.impedance
  field_simp [a.speed.ne']
  ring

theorem plate_jump (hu : u < a.c) (z : X) (A : Axis) :
    Jump (plate d a v b) (plate d a u b) axis a.c z A := by
  have hm : normalFlux (mass (plate d a v b)) axis a.c z =
      normalFlux (mass (plate d a u b)) axis a.c z := by
    rw [axial_flux,axial_flux,plate_mass_flux d a hv,plate_mass_flux d a hu]
  have hn : normalFlux (mass (plate d a v b)) axis a.c z ≠ 0 := by
    rw [axial_flux,plate_mass_flux d a hv]
    exact (neg_lt_zero.mpr (Solid.impedance_pos a)).ne
  exact (crossing_iff hm hn).mpr (plate_rank d a b hv z A)

theorem plate_front_flux (z : X) (A : Axis) :
    through (column (plate d a v b) A) a.c z =
      through (column (plate d a 0 b) A) a.c z ∧
    ∀ i, through (evolution (plate d a v b) i A) a.c z =
      through (evolution (plate d a 0 b) i A) a.c z := by
  simpa only [Jump,axial_flux] using plate_jump d a b hv a.speed z A

end Kasumi.Impact.Piola
#print axioms Kasumi.Impact.Piola.plate_column_smooth
#print axioms Kasumi.Impact.Piola.plate_evolution_smooth
#print axioms Kasumi.Impact.Piola.plate_constraint
#print axioms Kasumi.Impact.Piola.plate_lip_column
#print axioms Kasumi.Impact.Piola.plate_lip_evolution
#print axioms Kasumi.Impact.Piola.plate_conservative
#print axioms Kasumi.Impact.Piola.plate_normal
#print axioms Kasumi.Impact.Piola.plate_material
#print axioms Kasumi.Impact.Piola.plate_rank
#print axioms Kasumi.Impact.Piola.plate_jump
#print axioms Kasumi.Impact.Piola.plate_front_flux
