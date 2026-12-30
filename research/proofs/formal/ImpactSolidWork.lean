import ImpactSolid

/-! Work per unit area between the moving material boundary and the
elastic front. The heat flux is zero. The thermal change is accounted
for by background pressure, with equal elastic and kinetic gains. -/
noncomputable section
namespace Kasumi.Impact.Solid
open Coupled

theorem caloric_rate (a : Material) {J : ℝ → ℝ} {s t : ℝ} (h : HasDerivAt J s t) :
    HasDerivAt (fun r => caloric a (J r)) (-(a.p/a.ρ)*s) t := by
  convert (((h.const_sub 1).const_mul a.p).div_const a.ρ).const_add a.e using 1
  ring

theorem uniaxial_energy (a : Material) (J : ℝ) :
    energy a (uniaxial J) = a.c^2 / 2 * (J-1)^2 := by
  simp [energy,uniaxial_jac,uniaxial_strain,contract]

theorem uniaxial_stress (a : Material) (J : ℝ) (i j : Axis) :
    elastic (gradient a (uniaxial J)) (uniaxial J) i j =
      a.c^2 * (J-1) * (J * eye i j) := by
  rw [elastic_formula,uniaxial_jac,uniaxial_strain]
  simp [stretch,elastic]

/-- The derivative of the full specific internal energy along the
longitudinal loading path recovers the actual normal traction. -/
theorem loading (a : Material) {v : ℝ} (hv : v < a.c) (z : X) :
    HasDerivAt (fun J => a.ρ * (caloric a J + energy a (uniaxial J)))
      (stress (body a v) z 0 0) (stretchRatio a v) := by
  rw [pressure_law a hv,show eye 0 0 = 1 by simp [eye],mul_one]
  simp_rw [uniaxial_energy]
  have h := hasDerivAt_id' (stretchRatio a v)
  convert ((caloric_rate a h).add (((h.sub_const 1).pow 2).const_mul (a.c^2/2))).const_mul a.ρ using 1
  simp [stretchRatio,impedance]
  field_simp [a.speed.ne',a.density.ne']
  ring

theorem physical (a : Material) {v : ℝ} (h : 0 ≤ v) (hv : v < a.c) (z : X) :
    0 < (body a v).θ z ∧ a.e ≤ (body a v).e z ∧ 0 < (body a v).e z ∧
    0 < jac ((body a v).F z) ∧ jac ((body a v).F z) ≤ 1 := by
  have hj : stretchRatio a v ≤ 1 := sub_le_self _ (div_nonneg h a.speed.le)
  have he : a.e ≤ caloric a (stretchRatio a v) :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg a.base (sub_nonneg.mpr hj)) a.density.le)
  exact ⟨a.warm,he,a.warm.trans_le he,(mass_jac a hv z).1,by rwa [show (body a v).F z =
    uniaxial (stretchRatio a v) from rfl,uniaxial_jac]⟩

theorem compressed (a : Material) {v : ℝ} (h : 0 < v) (hv : v < a.c) (z : X) :
    jac ((body a v).F z) < 1 ∧ a.ρ < (body a v).ρ z ∧ stress (body a v) z 0 0 < -a.p ∧
    0 < (body a v).W ((body a v).F z) ∧ 0 < kinetic (body a v) z := by
  have hj : stretchRatio a v < 1 := sub_lt_self _ (div_pos h a.speed)
  have hw : 0 < (body a v).W ((body a v).F z) := by rw [stored]; positivity
  refine ⟨by simpa only [body,uniaxial_jac] using hj,?_,?_,hw,(equipartition a v z) ▸ hw⟩
  · exact (lt_div_iff₀ (ratio_pos a hv)).mpr (mul_lt_of_lt_one_right a.density hj)
  · rw [pressure_law a hv,show eye 0 0 = 1 by simp [eye],mul_one]
    exact neg_lt_neg (lt_add_of_pos_right _ (mul_pos (impedance_pos a) h))

theorem swept_mass (a : Material) {v : ℝ} (hv : v < a.c) (z : X) :
    (a.c - v) * (body a v).ρ z = impedance a := by
  have h := mass_flux a hv z
  change (body a v).ρ z * v - a.c * ((body a v).ρ z * 1) = -impedance a at h
  linear_combination -h

theorem thermal_work (a : Material) {v : ℝ} (hv : v < a.c) (z : X) :
    (a.c - v) * (body a v).ρ z * ((body a v).e z - a.e) = a.p * v := by
  rw [swept_mass a hv]
  simp [body,caloric,stretchRatio,impedance]
  field_simp [a.density.ne',a.speed.ne']
  ring

theorem mechanical_work (a : Material) {v : ℝ} (hv : v < a.c) (z : X) :
    (a.c - v) * (body a v).ρ z * (body a v).W ((body a v).F z) = impedance a * v^2/2 ∧
    (a.c - v) * (body a v).ρ z * kinetic (body a v) z = impedance a * v^2/2 ∧
    (a.c - v) * (body a v).ρ z * ((body a v).W ((body a v).F z) + kinetic (body a v) z) =
      (-stress (body a v) z 0 0 - a.p) * v := by
  rw [swept_mass a hv,←equipartition,stored,pressure_law a hv,show eye 0 0 = 1 by simp [eye]]
  exact ⟨by ring,by ring,by ring⟩

/-- Excess Eulerian energy density relative to the same mass at rest. -/
def excess (a : Material) (v : ℝ) (z : X) :=
  let b := body a v
  b.ρ z * (b.e z - a.e + b.W (b.F z) + kinetic b z)

theorem input_work (a : Material) {v : ℝ} (hv : v < a.c) (z : X) :
    (a.c - v) * excess a v z = -stress (body a v) z 0 0 * v := by
  unfold excess
  dsimp only
  linear_combination thermal_work a hv z + (mechanical_work a hv z).2.2

/-- With a unit transverse area, the actual spatial integral of excess
energy equals the time integral of traction power at the moving face. -/
theorem work_integral (a : Material) {v : ℝ} (hv : v < a.c) (t y w : ℝ) :
    (∫ x in v*t..a.c*t, excess a v ![t,x,y,w]) =
      ∫ s in (0:ℝ)..t, -stress (body a v) ![s,v*s,y,w] 0 0 * v := by
  have hx (x : ℝ) : excess a v ![t,x,y,w] = excess a v 0 := rfl
  have hs (s : ℝ) : stress (body a v) ![s,v*s,y,w] 0 0 = stress (body a v) 0 0 0 := by
    rw [pressure_law a hv,pressure_law a hv]
  simp_rw [hx,hs]
  rw [intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
  linear_combination t * input_work a hv 0

theorem positive_input (a : Material) {v : ℝ} (h : 0 < v) (hv : v < a.c) (z : X) :
    0 < -stress (body a v) z 0 0 * v ∧ 0 < excess a v z := by
  have hp : 0 < -stress (body a v) z 0 0 * v := by
    rw [pressure_law a hv,show eye 0 0 = 1 by simp [eye],mul_one,neg_neg]
    exact mul_pos (add_pos_of_nonneg_of_pos a.base (mul_pos (impedance_pos a) h)) h
  exact ⟨hp,pos_of_mul_pos_right (by rwa [input_work a hv]) (sub_nonneg.mpr hv.le)⟩

end Kasumi.Impact.Solid
#print axioms Kasumi.Impact.Solid.caloric_rate
#print axioms Kasumi.Impact.Solid.uniaxial_energy
#print axioms Kasumi.Impact.Solid.uniaxial_stress
#print axioms Kasumi.Impact.Solid.loading
#print axioms Kasumi.Impact.Solid.physical
#print axioms Kasumi.Impact.Solid.compressed
#print axioms Kasumi.Impact.Solid.swept_mass
#print axioms Kasumi.Impact.Solid.thermal_work
#print axioms Kasumi.Impact.Solid.mechanical_work
#print axioms Kasumi.Impact.Solid.input_work
#print axioms Kasumi.Impact.Solid.work_integral
#print axioms Kasumi.Impact.Solid.positive_input
