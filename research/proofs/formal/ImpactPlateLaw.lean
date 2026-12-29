import ImpactDissipation

/-! A shearing solid behind and ahead of a moving compressive front.
The transverse strain stores energy while leaving the normal traction
unchanged. The viscosity is constant per unit reference mass. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled

def distortion (J h : ℝ) : Mat := ![![J,0,0],![0,1,0],![0,h,1]]

def accumulated (d : Setup) (t : ℝ) := (t - d.start) * d.rate

def plate (d : Setup) (a : Solid.Material) (v : ℝ) (b : Bool) : Body where
  ρ := fun _ => a.ρ / Solid.stretchRatio a v
  p := fun _ => a.p
  e := fun z => Solid.caloric a (Solid.stretchRatio a v) + rising d (z 0)
  θ := fun z => a.e + rising d (z 0)
  v := fun z => axial v (d.rate * y b z)
  F := fun z => distortion (Solid.stretchRatio a v) (accumulated d (z 0))
  q := fun _ => 0
  W := Solid.energy a
  P := Solid.gradient a
  μ := fun _ => d.coeff * (a.ρ / Solid.stretchRatio a v)
  ζ := fun _ => 0
  solid := true

theorem distortion_jac (J h : ℝ) : jac (distortion J h) = J := by
  simp [jac,distortion,Matrix.det_fin_three]

theorem distortion_strain (J h : ℝ) :
    Solid.transverse (distortion J h) = ![![0,0,0],![0,h^2,h],![0,h,0]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp +decide [Solid.transverse,green,gram,eye,distortion,Fin.sum_univ_three]
  ring

theorem distortion_energy (a : Solid.Material) (J h : ℝ) :
    Solid.energy a (distortion J h) = a.c^2/2 * (J-1)^2 + a.c^2/4 * (2*h^2 + h^4) := by
  simp [Solid.energy,distortion_jac,distortion_strain,contract,Fin.sum_univ_three]
  left
  ring

theorem distortion_normal (a : Solid.Material) (J h : ℝ) (i : Axis) :
    elastic (Solid.gradient a (distortion J h)) (distortion J h) i 0 =
      elastic (Solid.gradient a (Solid.uniaxial J)) (Solid.uniaxial J) i 0 := by
  rw [Solid.uniaxial_stress,Solid.elastic_formula,distortion_jac,distortion_strain]
  simp [elastic,stretch,distortion,Fin.sum_univ_three]

theorem distortion_shear (a : Solid.Material) (J h : ℝ) :
    elastic (Solid.gradient a (distortion J h)) (distortion J h) 2 1 =
      a.c^2 * (h+h^3) := by
  rw [Solid.elastic_formula,distortion_jac,distortion_strain]
  simp +decide [elastic,stretch,distortion,Fin.sum_univ_three,eye]
  left
  ring

theorem plate_grad (d : Setup) (a : Solid.Material) (v : ℝ) (b : Bool) (z : X) :
    grad (plate d a v b) z = ![![0,0,0],![0,0,0],![0,d.rate,0]] := by
  have hy := ((hasFDerivAt_apply (𝕜:=ℝ) (2 : Slot) z).add_const
    (if b then 0 else (-1 : ℝ))).const_mul d.rate
  funext i j
  fin_cases i
  · fin_cases j <;> simp [grad,plate,axial,dx]
  · fin_cases j <;> simp [grad,plate,axial,dx]
  · change fderiv ℝ (fun x : X => d.rate * (x 2 + if b then 0 else (-1 : ℝ))) z
      (basis j.succ) = _
    rw [hy.fderiv]
    fin_cases j <;> simp +decide [basis,Pi.single_apply]

theorem plate_work (d : Setup) (a : Solid.Material) (v : ℝ) (b : Bool) (z : X) :
    reversible (plate d a v b) z = 0 := by
  simp [reversible,plate_grad,trace,Fin.sum_univ_three]

theorem plate_loss (d : Setup) (a : Solid.Material) (v : ℝ) (b : Bool) (z : X) :
    viscosity (plate d a v b) z = (a.ρ / Solid.stretchRatio a v) * solidRate d := by
  rw [viscosity,plate_grad]
  simp [plate,diss,sym,solidRate,Fin.sum_univ_three]
  ring

theorem plate_stored (d : Setup) (a : Solid.Material) (v : ℝ) (b : Bool) (z : X) :
    (plate d a v b).W ((plate d a v b).F z) = v^2/2 +
      a.c^2/4 * (2*(accumulated d (z 0))^2 + (accumulated d (z 0))^4) := by
  have h := Solid.stored a v z
  simp only [Solid.body,Solid.uniaxial_energy] at h
  simp only [plate,distortion_energy,h]

theorem plate_traction (d : Setup) (a : Solid.Material) (v : ℝ) (b : Bool) (z : X) :
    stress (plate d a v b) z 2 1 =
      a.ρ / Solid.stretchRatio a v *
      (a.c^2 * (accumulated d (z 0) + (accumulated d (z 0))^3) + d.coeff*d.rate) := by
  rw [stress,plate_grad]
  simp +decide [plate,distortion_shear,sym]
  ring

theorem plate_profile (d : Setup) (a : Solid.Material) {v : ℝ} (hv : v < a.c) (b : Bool) :
    Profile (plate d a v b) (a.ρ / Solid.stretchRatio a v) v (a.p + Solid.impedance a * v)
      (fun z => d.rate * y b z) := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_,fun _ => rfl⟩
  intro z i
  rw [← Solid.normal a hv z i,stress,stress,plate_grad]
  have hz : sym ![![0,0,0],![0,0,0],![0,d.rate,0]] i 0 = 0 := by
    fin_cases i <;> simp [sym]
  simp only [hz,plate,Solid.body,distortion_normal,mul_zero,zero_mul]

theorem plate_mass (d : Setup) (a : Solid.Material) {v : ℝ} (hv : v < a.c)
    (b : Bool) (z : X) :
    0 < jac ((plate d a v b).F z) ∧
      (plate d a v b).ρ z * jac ((plate d a v b).F z) = a.ρ := by
  simp only [plate,distortion_jac]
  exact ⟨Solid.ratio_pos a hv,div_mul_cancel₀ _ (Solid.ratio_pos a hv).ne'⟩

theorem plate_density (d : Setup) (a : Solid.Material) {v : ℝ} (hv : v < a.c)
    (b : Bool) (z : X) : 0 < (plate d a v b).ρ z :=
  div_pos a.density (Solid.ratio_pos a hv)

theorem plate_positive (d : Setup) (a : Solid.Material) {v : ℝ} (h : 0 ≤ v)
    (hv : v < a.c) (b : Bool) (z : X) (ht : d.start ≤ z 0) :
    0 < (plate d a v b).θ z ∧ 0 < (plate d a v b).e z ∧
    0 < viscosity (plate d a v b) z ∧ 0 < stress (plate d a v b) z 2 1 := by
  have hr : 0 ≤ rising d (z 0) := mul_nonneg (solid_pos d).le (sub_nonneg.mpr ht)
  have hs : 0 ≤ accumulated d (z 0) := mul_nonneg (sub_nonneg.mpr ht) d.strain.le
  have hp := div_pos a.density (Solid.ratio_pos a hv)
  rw [plate_loss,plate_traction]
  exact ⟨add_pos_of_pos_of_nonneg a.warm hr,
    add_pos_of_pos_of_nonneg (Solid.physical a h hv z).2.2.1 hr,mul_pos hp (solid_pos d),
    mul_pos hp (add_pos_of_nonneg_of_pos
      (mul_nonneg (sq_nonneg _) (add_nonneg hs (pow_nonneg hs _))) (mul_pos d.damping d.strain))⟩

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.distortion_jac
#print axioms Kasumi.Impact.Film.distortion_strain
#print axioms Kasumi.Impact.Film.distortion_energy
#print axioms Kasumi.Impact.Film.distortion_normal
#print axioms Kasumi.Impact.Film.distortion_shear
#print axioms Kasumi.Impact.Film.plate_grad
#print axioms Kasumi.Impact.Film.plate_work
#print axioms Kasumi.Impact.Film.plate_loss
#print axioms Kasumi.Impact.Film.plate_stored
#print axioms Kasumi.Impact.Film.plate_traction
#print axioms Kasumi.Impact.Film.plate_profile
#print axioms Kasumi.Impact.Film.plate_mass
#print axioms Kasumi.Impact.Film.plate_density
#print axioms Kasumi.Impact.Film.plate_positive
