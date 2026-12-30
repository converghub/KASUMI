import ImpactSolidLaw

/-! Longitudinal transmission in the finite-strain solid. The thermal part
includes the reversible work of a constant background pressure. Temperature
stays fixed. The two constant states carry zero heat flux and zero viscosity. -/
noncomputable section
namespace Kasumi.Impact.Solid
open Coupled Finset

def uniaxial (J : ℝ) : Mat := ![![J,0,0],![0,1,0],![0,0,1]]

def caloric (a : Material) (J : ℝ) := a.e + a.p * (1-J)/a.ρ

def body (a : Material) (v : ℝ) : Body where
  ρ := fun _ => a.ρ / stretchRatio a v
  e := fun _ => caloric a (stretchRatio a v)
  p := fun _ => a.p
  θ := fun _ => a.e
  v := fun _ => axial v 0
  F := fun _ => uniaxial (stretchRatio a v)
  q := fun _ => 0
  W := energy a
  P := gradient a
  μ := fun _ => 0
  ζ := fun _ => 0
  solid := true

theorem impedance_pos (a : Material) : 0 < impedance a := mul_pos a.density a.speed

theorem ratio_pos (a : Material) {v : ℝ} (hv : v < a.c) :
    0 < stretchRatio a v := sub_pos.mpr ((div_lt_one a.speed).mpr hv)

theorem uniaxial_jac (J : ℝ) : jac (uniaxial J) = J := by
  simp [jac,uniaxial,Matrix.det_fin_three]

theorem uniaxial_strain (J : ℝ) : transverse (uniaxial J) = 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp +decide [transverse,green,gram,uniaxial,eye,Fin.sum_univ_three]

theorem mass_jac (a : Material) {v : ℝ} (hv : v < a.c) (z : X) :
    0 < jac ((body a v).F z) ∧ (body a v).ρ z * jac ((body a v).F z) = a.ρ := by
  simp only [body,uniaxial_jac]
  exact ⟨ratio_pos a hv,div_mul_cancel₀ _ (ratio_pos a hv).ne'⟩

theorem stored (a : Material) (v : ℝ) (z : X) :
    (body a v).W ((body a v).F z) = v^2/2 := by
  simp [body,energy,uniaxial_strain,contract,uniaxial_jac,stretchRatio]
  field_simp [a.speed.ne']
  ring

theorem equipartition (a : Material) (v : ℝ) (z : X) :
    (body a v).W ((body a v).F z) = kinetic (body a v) z := by
  rw [stored]
  simp [kinetic,body,axial,Fin.sum_univ_three]

theorem pressure_law (a : Material) {v : ℝ} (hv : v < a.c) (z : X) (i j : Axis) :
    stress (body a v) z i j = -(a.p + impedance a * v) * eye i j := by
  simp only [stress,body,zero_mul,mul_zero,add_zero,elastic_formula,uniaxial_jac,uniaxial_strain]
  have ht : elastic (stretch (uniaxial (stretchRatio a v)) 0) (uniaxial (stretchRatio a v)) i j = 0 := by
    simp [elastic,stretch]
  rw [ht,mul_zero,add_zero]
  have hp : (if i = j then -a.p else 0) = -a.p * eye i j := by
    simp [eye,mul_ite]
  rw [hp]
  have hm : (a.ρ / stretchRatio a v) * stretchRatio a v = a.ρ :=
    div_mul_cancel₀ _ (ratio_pos a hv).ne'
  have h : a.c^2 * (stretchRatio a v - 1) = -a.c * v := by
    simp [stretchRatio]
    field_simp [a.speed.ne']
    ring
  rw [h]
  unfold impedance
  linear_combination -a.c * v * eye i j * hm

theorem normal (a : Material) {v : ℝ} (hv : v < a.c) (z : X) (i : Axis) :
    stress (body a v) z i 0 = -(a.p + impedance a * v) * axis i := by
  rw [pressure_law a hv]
  fin_cases i <;> simp +decide [eye,axis]

def uniform (C : Current) : Prop := ∀ k x, C k x = C k 0

theorem uniform_currents (a : Material) (v : ℝ) :
    uniform (mass (body a v)) ∧ (∀ i, uniform (momentum (body a v) i)) ∧
    uniform (total (body a v)) ∧ uniform (thermal (body a v)) := by
  have hs (x : X) : stress (body a v) x = stress (body a v) 0 := by
    funext i j
    simp only [stress,body,zero_mul,mul_zero]
  refine ⟨fun _ _ => rfl,fun _ _ _ => ?_,fun _ _ => ?_,fun _ _ => rfl⟩ <;>
    simp only [total,momentum,traction,hs] <;> rfl

theorem uniform_smooth {C : Current} (h : uniform C) (k : Slot) :
    ContDiff ℝ 1 (C k) := by
  rw [show C k = (fun _ => C k 0) from funext (h k)]
  exact contDiff_const

theorem uniform_div {C : Current} (h : uniform C) (z : X) : divergence C z = 0 := by
  refine sum_eq_zero fun k _ => ?_
  rw [show C k = (fun _ => C k 0) from funext (h k)]
  simp [dx]

theorem smooth (a : Material) (v : ℝ) :
    (∀ k, ContDiff ℝ 1 (mass (body a v) k)) ∧
    (∀ i k, ContDiff ℝ 1 (momentum (body a v) i k)) ∧
    (∀ k, ContDiff ℝ 1 (total (body a v) k)) ∧
    (∀ k, ContDiff ℝ 1 (thermal (body a v) k)) := by
  obtain ⟨m,p,t,u⟩ := uniform_currents a v
  exact ⟨uniform_smooth m,fun i => uniform_smooth (p i),uniform_smooth t,uniform_smooth u⟩

theorem equations (a : Material) {v : ℝ} (hv : v < a.c) (z : X) :
    Equations (body a v) z 0 0 := by
  obtain ⟨hm,hp,ht,hu⟩ := smooth a v
  have reg : Regular (body a v) z :=
    ⟨potential a,fun _ => differentiableAt_const _,fun _ _ => differentiableAt_const _,
      fun k => (hm k).differentiable le_rfl z,fun i k => (hp i k).differentiable le_rfl z,
      fun k => (hu k).differentiable le_rfl z,fun k => (ht k).differentiable le_rfl z⟩
  obtain ⟨m,p,t,_⟩ := uniform_currents a v
  refine ⟨reg,div_pos a.density (ratio_pos a hv),le_rfl,le_rfl,uniform_div m z,
    fun i => by simp [uniform_div (p i)],uniform_div t z,?_⟩
  intro i j
  simp [advect,stretch,grad,dF,dx,body]

theorem layer (a : Material) {v : ℝ} (hv : v < a.c) :
    Layer (body a v) (a.ρ / stretchRatio a v) v (a.p + impedance a * v) 0 := by
  refine ⟨equations a hv,fun _ => rfl,fun _ => rfl,normal a hv,fun _ => rfl,?_,?_⟩
  · intro z
    simp [reversible,trace,grad,dx,body]
  · intro z
    simp [viscosity,diss,body]

theorem mass_flux (a : Material) {v : ℝ} (hv : v < a.c) (z : X) :
    through (mass (body a v)) a.c z = -impedance a := by
  change a.ρ / stretchRatio a v * v - a.c * (a.ρ / stretchRatio a v * 1) = _
  have w : v - a.c = stretchRatio a v * (-a.c) := by
    unfold stretchRatio
    field_simp [a.speed.ne']
    ring
  rw [mul_one,mul_comm a.c,←mul_sub,w,←mul_assoc,div_mul_cancel₀ _ (ratio_pos a hv).ne']
  simp [impedance]

theorem momentum_flux (a : Material) {v : ℝ} (hv : v < a.c) (z : X) (i : Axis) :
    through (momentum (body a v) i) a.c z = a.p * axis i := by
  have vel : (body a v).v z i = v * axis i := by
    fin_cases i <;> simp [body,axis,axial]
  change mass (body a v) 1 z * (body a v).v z i - stress (body a v) z i 0 -
    a.c * (mass (body a v) 0 z * (body a v).v z i - 0) = _
  have h := mass_flux a hv z
  unfold through at h
  rw [vel,normal a hv]
  linear_combination v * axis i * h

theorem thermal_flux (a : Material) {v : ℝ} (hv : v < a.c) (z : X) :
    through (thermal (body a v)) a.c z = -impedance a * a.e - a.p * v := by
  change mass (body a v) 1 z * (body a v).e z + 0 -
    a.c * (mass (body a v) 0 z * (body a v).e z + 0) = _
  rw [add_zero,add_zero,←mul_assoc,←sub_mul]
  change through (mass (body a v)) a.c z * _ = _
  rw [mass_flux a hv]
  simp [body,caloric,stretchRatio,impedance]
  field_simp [a.density.ne',a.speed.ne']
  ring

theorem work (a : Material) {v : ℝ} (hv : v < a.c) (z : X) :
    through (thermal (body a 0)) a.c z - through (thermal (body a v)) a.c z = a.p * v := by
  rw [thermal_flux a a.speed,thermal_flux a hv]
  ring

theorem total_flux (a : Material) {v : ℝ} (hv : v < a.c) (z : X) :
    through (total (body a v)) a.c z = -impedance a * a.e := by
  have h (k : Slot) : total (body a v) k z =
      thermal (body a v) k z + momentum (body a v) 0 k z * v := by
    rw [total,equipartition,sub_self,mul_zero,add_zero,Fin.sum_univ_three]
    simp [body,axial]
  have hp := momentum_flux a hv z 0
  have hu := thermal_flux a hv z
  unfold through at hp hu ⊢
  rw [h,h]
  rw [show axis 0 = 1 from rfl] at hp
  linear_combination hu + v * hp

theorem jump (a : Material) {v : ℝ} (hv : v < a.c) (z : X) :
    JumpAt (body a v) (body a 0) a.c z := by
  constructor
  · rw [mass_flux a hv,mass_flux a a.speed]
  · intro i
    rw [momentum_flux a hv,momentum_flux a a.speed]
  · rw [total_flux a hv,total_flux a a.speed]

end Kasumi.Impact.Solid
#print axioms Kasumi.Impact.Solid.impedance_pos
#print axioms Kasumi.Impact.Solid.ratio_pos
#print axioms Kasumi.Impact.Solid.uniaxial_jac
#print axioms Kasumi.Impact.Solid.uniaxial_strain
#print axioms Kasumi.Impact.Solid.mass_jac
#print axioms Kasumi.Impact.Solid.stored
#print axioms Kasumi.Impact.Solid.equipartition
#print axioms Kasumi.Impact.Solid.pressure_law
#print axioms Kasumi.Impact.Solid.normal
#print axioms Kasumi.Impact.Solid.uniform_currents
#print axioms Kasumi.Impact.Solid.uniform_smooth
#print axioms Kasumi.Impact.Solid.uniform_div
#print axioms Kasumi.Impact.Solid.smooth
#print axioms Kasumi.Impact.Solid.equations
#print axioms Kasumi.Impact.Solid.layer
#print axioms Kasumi.Impact.Solid.mass_flux
#print axioms Kasumi.Impact.Solid.momentum_flux
#print axioms Kasumi.Impact.Solid.thermal_flux
#print axioms Kasumi.Impact.Solid.work
#print axioms Kasumi.Impact.Solid.total_flux
#print axioms Kasumi.Impact.Solid.jump
