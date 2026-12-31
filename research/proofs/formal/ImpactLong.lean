import ImpactRibbon
import ImpactEntropyLaw

/-! Longitudinal contacts and shocks on each strip. Only the normal
traction and the normal heat flux enter the transfer. In particular,
the comparison gas at a shock need not reproduce the bulk shear stress
or the transverse heat current of the liquid. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled PhaseAffine

variable {B L R : Body} {ρ η u p : ℝ} {w f : Scalar}

theorem profile_layer (h : Layer B ρ u p w) : Profile B ρ u p w :=
  ⟨h.density,h.velocity,h.normal,fun z => congrFun (h.insulated z) 0⟩

theorem normal_relative (h : Profile B ρ u p w) (z : X) :
    through (mass B) u z = 0 ∧ (∀ j, through (momentum B j) u z = p * axis j) ∧
    through (total B) u z = p*u ∧ through (thermal B) u z = 0 := by
  have hm : through (mass B) u z = 0 := by
    rw [mass_flux,h.velocity]
    change B.ρ z * (u-u) = 0
    rw [sub_self,mul_zero]
  have ht : through (thermal B) u z = 0 := by
    rw [thermal_flux,Seam.relative,h.velocity,axial_normal,axis_val,h.insulated,
      sub_self,zero_mul,zero_add]
  refine ⟨hm,fun j => ?_,?_,ht⟩
  · rw [momentum_flux,hm,h.normal,zero_mul,zero_sub,neg_mul,neg_neg]
  rw [total_flux,ht,hm,Impact.normal_power (h.normal z),h.velocity]
  change 0 + 0 * _ - -p*u = _
  ring

theorem normal_power (h : Profile B ρ u p w) (z : X) :
    through (total B) u z = p*u :=
  (normal_relative h z).2.2.1

theorem normal_traction (h : Profile B ρ u p w) (z : X) :
    Contact.traction axis (Seam.state B z) = fun j => -p * axis j := by
  funext j
  rw [←h.normal z j]
  simp [Contact.traction,dot,axis,Seam.state,Fin.sum_univ_three]

theorem normal_surface (h : Profile B ρ u p w) (z : X) :
    Contact.mass axis (axial u 0) (Seam.state B z) = 0 ∧
    Contact.energy axis (axial u 0) (Seam.state B z) = p*u := by
  have hm : Contact.mass axis (axial u 0) (Seam.state B z) = 0 := by
    simp [Contact.mass,Seam.state,h.velocity,axial_normal]
  refine ⟨hm,?_⟩
  rw [Contact.energy,hm,normal_traction h]
  simp only [Seam.state,axis_val,h.insulated,zero_mul,zero_add,zero_sub,h.velocity]
  simp [dot,Fin.sum_univ_three,axis,axial]

theorem normal_law (hl : Profile L ρ u p w) (hr : Profile R η u p f)
    (dl : 0 < ρ) (dr : 0 < η) (z : X) : Contact.Law (interface L R u z) := by
  obtain ⟨ml,el⟩ := normal_surface hl z
  obtain ⟨mr,er⟩ := normal_surface hr z
  refine ⟨axis_unit,?_,?_,le_rfl,le_rfl,?_,?_,fun j => ?_,fun j => ?_,?_⟩
  · simpa only [interface,Seam.state,hl.density] using dl
  · simpa only [interface,Seam.state,hr.density] using dr
  · simp [interface,Seam.state,hl.velocity,axial_normal]
  · simp [interface,Seam.state,hr.velocity,axial_normal]
  · simp [interface,Contact.momentum,ml,mr,normal_traction hl,normal_traction hr]
  · simp only [interface,normal_traction hl]
    simp [dot,Fin.sum_univ_three,axis]
  · simp [interface,el,er,Contact.storage,Contact.rim]

theorem normal_contact (hl : Profile L ρ u p w) (hr : Profile R η u p f)
    (dl : 0 < ρ) (dr : 0 < η) (z : X) :
    Transfer L R u 0 0 z ∧ Seam.Joint L R z axis u 0 0 0 := by
  obtain ⟨ml,vl,el,tl⟩ := normal_relative hl z
  obtain ⟨mr,vr,er,tr⟩ := normal_relative hr z
  refine ⟨⟨⟨ml.trans mr.symm,fun j => (vl j).trans (vr j).symm,el.trans er.symm⟩,
    by rw [tl,tr,sub_self,add_zero],le_rfl⟩,?_⟩
  have h := Seam.Joint.surface rfl rfl rfl (axial_normal u 0).symm (normal_law hl hr dl dr z)
  simpa only [Contact.slip,interface,zero_mul] using h

/-- Equality of the temporal and longitudinal components separately. -/
theorem wet_currents (d : Setup) (a : Fluid) (u : ℝ) (b i : Bool) (j : Channel) (z : X) :
    j.flow (wet d a u b i) 0 z = j.flow (Pulse.branch a u (lateral d b i)) 0 z ∧
    j.flow (wet d a u b i) 1 z = j.flow (Pulse.branch a u (lateral d b i)) 1 z := by
  have ht (k : Axis) : traction (wet d a u b i) k 1 z =
      traction (Pulse.branch a u (lateral d b i)) k 1 z := by
    change stress (wet d a u b i) z k 0 = stress (Pulse.branch a u (lateral d b i)) z k 0
    rw [(wet_profile d a u b i).normal,fluid_stress (Pulse.branch_gas a u (lateral d b i) z)]
    simp [FrontHeat.p,Fluid.state,Fluid.P]
  constructor
  · cases j <;> rfl
  cases j <;> simp only [Channel.flow,total,momentum,ht] <;> rfl

theorem wet_through (d : Setup) (a : Fluid) (u : ℝ) (b i : Bool) (j : Channel) (s : ℝ) (z : X) :
    through (j.flow (wet d a u b i)) s z =
      through (j.flow (Pulse.branch a u (lateral d b i))) s z := by
  obtain ⟨ht,hx⟩ := wet_currents d a u b i j z
  rw [through,through,ht,hx]

theorem wet_transfer (d : Setup) (a e : Fluid) (u v : ℝ) (b i : Bool) (z : X)
    {s c q : ℝ} (h : Transfer (Pulse.branch a u (lateral d b i))
      (Pulse.branch e v (lateral d b i)) s c q z) :
    Transfer (wet d a u b i) (wet d e v b i) s c q z := by
  have jump (j : Channel) : through (j.flow (wet d e v b i)) s z -
      through (j.flow (wet d a u b i)) s z = j.weight * (c+q) := by
    rw [wet_through,wet_through,h.jump_rate]
  have pass (j : Channel) (hj : j.weight = 0) :
      through (j.flow (wet d a u b i)) s z = through (j.flow (wet d e v b i)) s z :=
    (sub_eq_zero.mp (by rw [jump,hj,zero_mul])).symm
  refine ⟨⟨pass .density rfl,fun k => pass (.impulse k) rfl,pass .energy rfl⟩,?_,h.nonneg⟩
  simpa only [Channel.weight,one_mul] using jump .caloric

theorem wet_right (d : Setup) (a : Fluid) {x : ℝ} (hx : 0 < x) (b i : Bool) (z : X) :
    Transfer (wet d (a.post x hx.le) (a.v x) b i) (wet d a 0 b i)
      (a.s x) (a.work x) (a.heat x) z := by
  apply wet_transfer
  have h := a.right_front hx 0 (lateral d b i z)
  simp only [zero_add] at h
  exact (h.transfer (Pulse.branch_gas (a.post x hx.le) (a.v x) (lateral d b i) z)
    (Pulse.branch_gas a 0 (lateral d b i) z)).1

theorem wet_left (d : Setup) (a : Fluid) {x : ℝ} (hx : 0 < x) (u : ℝ) (b i : Bool) (z : X) :
    Transfer (wet d a u b i) (wet d (a.post x hx.le) (u-a.v x) b i)
      (u-a.s x) (a.work x) (a.heat x) z := by
  apply wet_transfer
  exact ((a.left_front hx u (lateral d b i z)).transfer
    (Pulse.branch_gas a u (lateral d b i) z)
    (Pulse.branch_gas (a.post x hx.le) (u-a.v x) (lateral d b i) z)).1

theorem wet_entropy_scaled (a : Fluid) (b : Bool) (z : X) :
    wetEntropy a b z = a.entropy / factor b z := by
  rw [wetEntropy,effCv,Fluid.entropy,div_mul_eq_mul_div]

theorem wet_entropy_post (a : Fluid) {x : ℝ} (hx : 0 ≤ x) (b : Bool) (z : X) :
    wetEntropy (a.post x hx) b z = wetEntropy a b z + effCv a b z * a.σ x := by
  rw [wet_entropy_scaled,wet_entropy_scaled,a.entropy_post,add_div,effCv,div_mul_eq_mul_div]

theorem wet_entropy_through (d : Setup) (a : Fluid) (u : ℝ) (b i : Bool) (s : ℝ) (z : X) :
    through (wetEntropyFlux d a u b i) s z =
      through (mass (wet d a u b i)) s z * wetEntropy a b z := by
  rw [wet_entropy_current,through,through]
  simp +decide [crossCurrent]
  ring

theorem wet_right_entropy (d : Setup) (a : Fluid) {x : ℝ} (hx : 0 < x) (b i : Bool) (z : X)
    (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    through (wetEntropyFlux d a 0 b i) (a.s x) z -
      through (wetEntropyFlux d (a.post x hx.le) (a.v x) b i) (a.s x) z =
        a.Z x * effCv a b z * a.σ x ∧ 0 < a.Z x * effCv a b z * a.σ x := by
  refine ⟨?_,mul_pos (mul_pos (a.Z_pos hx.le) (effCv_pos a b z hz)) (a.σ_pos hx)⟩
  rw [wet_entropy_through,wet_entropy_through,(wet_right d a hx b i z).jump.mass_eq,
    wet_entropy_post,mass_flux,←a.rho_s]
  change a.ρ * (0-a.s x) * _ - a.ρ * (0-a.s x) * _ = _
  ring

theorem wet_left_entropy (d : Setup) (a : Fluid) {x : ℝ} (hx : 0 < x) (u : ℝ) (b i : Bool) (z : X)
    (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    through (wetEntropyFlux d (a.post x hx.le) (u-a.v x) b i) (u-a.s x) z -
      through (wetEntropyFlux d a u b i) (u-a.s x) z =
        a.Z x * effCv a b z * a.σ x ∧ 0 < a.Z x * effCv a b z * a.σ x := by
  refine ⟨?_,mul_pos (mul_pos (a.Z_pos hx.le) (effCv_pos a b z hz)) (a.σ_pos hx)⟩
  rw [wet_entropy_through,wet_entropy_through,←(wet_left d a hx u b i z).jump.mass_eq,
    wet_entropy_post,mass_flux,←a.rho_s]
  change a.ρ * (u-(u-a.s x)) * _ - a.ρ * (u-(u-a.s x)) * _ = _
  ring

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.profile_layer
#print axioms Kasumi.Impact.Film.normal_relative
#print axioms Kasumi.Impact.Film.normal_power
#print axioms Kasumi.Impact.Film.normal_traction
#print axioms Kasumi.Impact.Film.normal_surface
#print axioms Kasumi.Impact.Film.normal_law
#print axioms Kasumi.Impact.Film.normal_contact
#print axioms Kasumi.Impact.Film.wet_currents
#print axioms Kasumi.Impact.Film.wet_through
#print axioms Kasumi.Impact.Film.wet_transfer
#print axioms Kasumi.Impact.Film.wet_right
#print axioms Kasumi.Impact.Film.wet_left
#print axioms Kasumi.Impact.Film.wet_entropy_scaled
#print axioms Kasumi.Impact.Film.wet_entropy_post
#print axioms Kasumi.Impact.Film.wet_entropy_through
#print axioms Kasumi.Impact.Film.wet_right_entropy
#print axioms Kasumi.Impact.Film.wet_left_entropy
