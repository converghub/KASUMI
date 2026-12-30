import ImpactDirection

/-! Fluxes in a moving frame, including traction power. A frictionless
material contact can transmit energy even though its mass flux vanishes. -/
noncomputable section
namespace Kasumi.Impact
open Coupled PhaseAffine NormalTrace

variable {b : Body} {ρ u P : ℝ} {w : Scalar} {z : X}

theorem mass_flux (b : Body) (s : ℝ) (z : X) :
    through (mass b) s z = b.ρ z * (b.v z 0 - s) := by
  change b.ρ z * b.v z 0 - s * (b.ρ z * 1) = _
  ring

theorem momentum_flux (b : Body) (i : Axis) (s : ℝ) (z : X) :
    through (momentum b i) s z = through (mass b) s z * b.v z i - stress b z i 0 := by
  change mass b 1 z * b.v z i - stress b z i 0 - s * (mass b 0 z * b.v z i - 0) = _
  unfold through
  ring

theorem thermal_flux (b : Body) (s : ℝ) (z : X) :
    through (thermal b) s z = Seam.relative b z axis s := by
  rw [Seam.relative,axis_val,axis_val]
  change b.ρ z * b.v z 0 * b.e z + b.q z 0 - s * (b.ρ z * 1 * b.e z + 0) = _
  ring

theorem total_flux (b : Body) (s : ℝ) (z : X) :
    through (total b) s z =
      through (thermal b) s z + through (mass b) s z * (b.W (b.F z) + kinetic b z)
        - ∑ i, stress b z i 0 * b.v z i := by
  unfold through
  rw [total_formula,total_formula]
  have e : (∑ i, traction b i 0 z * b.v z i) = 0 := by simp [traction]
  rw [e]
  have h (i : Axis) : traction b i 1 z = stress b z i 0 := rfl
  simp only [h]
  ring

theorem normal_power {V : Vec} (h : ∀ i, stress b z i 0 = -P * axis i) :
    ∑ i, stress b z i 0 * V i = -P * V 0 := by
  simp only [h,mul_assoc,←Finset.mul_sum]
  rw [←axis_val V]
  rfl

namespace Layer

theorem relative (h : Layer b ρ u P w) (z : X) :
    through (mass b) u z = 0 ∧ (∀ i, through (momentum b i) u z = P * axis i) ∧
    through (total b) u z = P*u ∧ through (thermal b) u z = 0 := by
  have hm : through (mass b) u z = 0 := by
    rw [mass_flux,h.velocity]
    change b.ρ z * (u-u) = 0
    ring
  have ht : through (thermal b) u z = 0 := by
    simp [thermal_flux,Seam.relative,h.insulated,h.velocity,axis_val,axial]
  refine ⟨hm,fun i => ?_,?_,ht⟩
  · rw [momentum_flux,h.normal,hm]
    ring
  rw [total_flux,ht,hm,normal_power (h.normal z),h.velocity]
  change 0 + 0 * _ - -P*u = _
  ring

theorem thermal_zero (h : Layer b ρ u P w) (z : X) :
    divergence (thermal b) z = 0 := by
  simp [(exact_rate (h.equations z)).1,h.work,h.visc]

end Layer

def interface (l r : Body) (u : ℝ) (z : X) : Contact.Face :=
  ⟨axis,axial u 0,Seam.state l z,Seam.state r z,0,0,0,0⟩

theorem cotrace (h : Layer b ρ u P w) (z : X) :
    Contact.traction axis (Seam.state b z) = fun i => -P * axis i := by
  funext i
  rw [←h.normal z i]
  simp [Contact.traction,dot,axis,Seam.state,Fin.sum_univ_three,Contact.last3]

theorem contact_flux (h : Layer b ρ u P w) (z : X) :
    Contact.mass axis (axial u 0) (Seam.state b z) = 0 ∧
    Contact.energy axis (axial u 0) (Seam.state b z) = P*u := by
  have hm : Contact.mass axis (axial u 0) (Seam.state b z) = 0 := by
    simp [Contact.mass,Seam.state,h.velocity,axial_normal]
  refine ⟨hm,?_⟩
  rw [Contact.energy,hm,cotrace h]
  simp [Seam.state,h.insulated,h.velocity,dot,Fin.sum_univ_three,axis,axial,Contact.last3]

variable {l r : Body} {η : ℝ} {f : Scalar}

theorem contact_law (hl : Layer l ρ u P w) (hr : Layer r η u P f) (z : X) :
    Contact.Law (interface l r u z) := by
  obtain ⟨ml,el⟩ := contact_flux hl z
  obtain ⟨mr,er⟩ := contact_flux hr z
  refine ⟨axis_unit,(hl.equations z).density,(hr.equations z).density,
    le_rfl,le_rfl,?_,?_,fun i => ?_,fun i => ?_,?_⟩
  · simp [interface,Seam.state,hl.velocity,axial_normal]
  · simp [interface,Seam.state,hr.velocity,axial_normal]
  · simp only [interface,Contact.momentum,ml,mr,cotrace hl,cotrace hr]
    ring
  · simp only [interface,cotrace hl]
    simp [dot,Fin.sum_univ_three,axis,Contact.last3]
  · simp [interface,el,er,Contact.storage,Contact.rim]

structure Transfer (l r : Body) (s c h : ℝ) (z : X) : Prop where
  jump : JumpAt l r s z
  thermal_eq : through (thermal r) s z - through (thermal l) s z = c + h
  nonneg : 0 ≤ h

theorem contact (hl : Layer l ρ u P w) (hr : Layer r η u P f) (z : X) :
    Transfer l r u 0 0 z ∧ Seam.Joint l r z axis u 0 0 0 := by
  obtain ⟨ml,vl,el,tl⟩ := hl.relative z
  obtain ⟨mr,vr,er,tr⟩ := hr.relative z
  refine ⟨⟨⟨ml.trans mr.symm,fun i => (vl i).trans (vr i).symm,el.trans er.symm⟩,
    by rw [tl,tr]; ring,le_rfl⟩,?_⟩
  have h := Seam.Joint.surface rfl rfl rfl (axial_normal u 0).symm (contact_law hl hr z)
  simpa only [Contact.slip,interface,zero_mul] using h

theorem transmit_iff (hl : Layer l ρ u P w) {v Q : ℝ} (hr : Layer r η v Q f) (z : X) :
    JumpAt l r u z ↔ (u = v ∧ P = Q) := by
  constructor
  · intro h
    have e := h.mass_eq
    rw [(hl.relative z).1,mass_flux,hr.velocity] at e
    change 0 = r.ρ z * (v-u) at e
    have eu := (sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left
      (hr.equations z).density.ne')).symm
    subst v
    have t := h.momentum_eq 0
    rw [(hl.relative z).2.1,(hr.relative z).2.1] at t
    simpa [axis] using t
  rintro ⟨rfl,rfl⟩
  exact (contact hl hr z).1.jump

variable {g : StiffPhase.EOS} {x y : State Axis}

theorem fluid_stress (h : Seam.Gas g b z x) (i : Axis) :
    stress b z i 0 = -FrontHeat.p g x * axis i := by
  rw [h.inviscid,h.pressure]
  fin_cases i <;> simp [axis,Contact.last3]

theorem fluid_flux (h : Seam.Gas g b z x) (s : ℝ) :
    through (mass b) s z = j axis s x ∧
    (∀ i, through (momentum b i) s z = j axis s x*x.v i + FrontHeat.p g x*axis i) ∧
    through (total b) s z = (NormalTrace.u axis x - s)*FrontHeat.E g x +
      FrontHeat.p g x * NormalTrace.u axis x := by
  have hn : NormalTrace.u axis x = x.v 0 := axis_val x.v
  have hm : through (mass b) s z = j axis s x := by
    rw [mass_flux,h.density,h.velocity,j,hn]
  refine ⟨hm,fun i => ?_,?_⟩
  · rw [momentum_flux,hm,h.velocity,fluid_stress h]
    ring
  rw [total_flux,hm,thermal_flux,Seam.gas_flux h,normal_power (fluid_stress h),
    kinetic,h.velocity,h.unloaded,FrontHeat.E,FrontHeat.flux,j,hn]
  ring

theorem jump_of_rh {s : ℝ} (hl : Seam.Gas g l z x) (hr : Seam.Gas g r z y)
    (h : FrontHeat.RH g axis s x y) : JumpAt l r s z := by
  obtain ⟨ml,vl,el⟩ := fluid_flux hl s
  obtain ⟨mr,vr,er⟩ := fluid_flux hr s
  exact ⟨ml.trans (h.mass.trans mr.symm),fun i => (vl i).trans
    ((h.momentum i).trans (vr i).symm),el.trans (h.energyFlux.trans er.symm)⟩

namespace Front

theorem transfer {a : Fluid} {d s : ℝ} (h : Front a d s x y)
    (hl : Seam.Gas a.g l z x) (hr : Seam.Gas a.g r z y) :
    Transfer l r s (a.work d) (a.heat d) z ∧ Seam.Joint l r z axis s (a.work d) (a.heat d) 0 := by
  have hj := Seam.Joint.front hl hr h.law
  rw [h.reversible,h.irreversible] at hj
  have t := Seam.joint_rate hj
  refine ⟨⟨jump_of_rh hl hr (FrontHeat.admissibility.mp h.law).1,
    ?_,t.2.1⟩,hj⟩
  simpa only [thermal_flux,add_zero] using t.1

end Front

end Kasumi.Impact
#print axioms Kasumi.Impact.mass_flux
#print axioms Kasumi.Impact.momentum_flux
#print axioms Kasumi.Impact.thermal_flux
#print axioms Kasumi.Impact.total_flux
#print axioms Kasumi.Impact.normal_power
#print axioms Kasumi.Impact.Layer.relative
#print axioms Kasumi.Impact.Layer.thermal_zero
#print axioms Kasumi.Impact.cotrace
#print axioms Kasumi.Impact.contact_flux
#print axioms Kasumi.Impact.contact_law
#print axioms Kasumi.Impact.contact
#print axioms Kasumi.Impact.transmit_iff
#print axioms Kasumi.Impact.fluid_stress
#print axioms Kasumi.Impact.fluid_flux
#print axioms Kasumi.Impact.jump_of_rh
#print axioms Kasumi.Impact.Front.transfer
