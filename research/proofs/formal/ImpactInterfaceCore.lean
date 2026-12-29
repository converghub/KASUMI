import ImpactInterfaceShock
import ImpactInterfaceGas
import ImpactInterfaceSlide

/-! All channels use traces of the same bodies at the same point. The
last two indices are the jumps of bulk momentum and total energy. A curved
surface with tension needs both even when no mass crosses it. -/
noncomputable section
namespace Kasumi.Impact.Interface
open Coupled Finset PhaseAffine

inductive Law (l r : Body) (x : X) (ν : Vec) (D : ℝ) : ℝ → ℝ → ℝ → Vec → ℝ → Prop
  | pass (h : Seam.state l x = Seam.state r x) (e : l.e x = r.e x) :
      Law l r x ν D 0 0 0 0 0
  | front {g : StiffPhase.EOS} {a b : NormalTrace.State Axis}
      (left : Gas g l x a ν) (right : Gas g r x b ν) (law : FrontHeat.Oriented g ν D a b) :
      Law l r x ν D (FrontHeat.revBoth g ν D a b) (FrontHeat.shockBoth g ν D a b) 0 0 0
  | surface {F : Contact.Face} (left : Seam.state l x = F.L) (right : Seam.state r x = F.R)
      (hn : ν = F.n) (hw : D = dot F.n F.w) (law : Contact.Law F) :
      Law l r x ν D 0 0 (Contact.slip F) (capillary ν F.γ F.κ) (surfacePower D F.γ F.κ)
  | solid {u : Caloric} {a b : ℝ} (h : SolidFront l r x ν D u a b) :
      Law l r x ν D (isentropic l r x ν D u a b) (heating l r x ν D u a b) 0 0 0
  | slide {B : Boundary} (h : Slide B l r x ν D) :
      Law l r x ν D 0 0 (sliding B l r x) (capillary ν B.γ B.κ) (surfacePower D B.γ B.κ)

variable {l r : Body} {x : X} {ν : Vec} {D c s j e : ℝ} {f : Vec}

theorem seam (h : Seam.Joint l r x ν D c s j) :
    ∃ f e, Law l r x ν D c s j f e := by
  cases h with
  | pass a b => exact ⟨_,_,.pass a b⟩
  | front a b t => exact ⟨_,_,.front (toGas a ν) (toGas b ν) t⟩
  | surface a b n w t => exact ⟨_,_,.surface a b n w t⟩

theorem seam_heat (h : Seam.Joint l r x ν D c s j) :
    normal (thermal r) x ν D - normal (thermal l) x ν D = c+s+j ∧ 0 ≤ s ∧ 0 ≤ j := by
  rw [thermal_relative,thermal_relative]
  exact Seam.joint_rate h

theorem jump (hn : dot ν ν = 1) (h : Law l r x ν D c s j f e) :
    normal (mass r) x ν D = normal (mass l) x ν D ∧
    (∀ i, normal (momentum r i) x ν D - normal (momentum l i) x ν D = f i) ∧
    normal (total r) x ν D - normal (total l) x ν D = e ∧
    normal (thermal r) x ν D - normal (thermal l) x ν D = c+s+j ∧ 0 ≤ s ∧ 0 ≤ j := by
  cases h with
  | pass a b =>
    obtain ⟨ml,pl,el⟩ := normal_contact l x ν (D • ν)
    obtain ⟨mr,pr,er⟩ := normal_contact r x ν (D • ν)
    rw [frame_speed hn D,a] at ml pl el
    rw [frame_speed hn D] at mr pr er
    exact ⟨mr.trans ml.symm,fun i => sub_eq_zero.mpr ((pr i).trans (pl i).symm),
      sub_eq_zero.mpr (er.trans el.symm),seam_heat (.pass a b)⟩
  | front a b t =>
    have rh := (FrontHeat.admissibility.mp t).1
    obtain ⟨ml,pl,el⟩ := normal_front a D
    obtain ⟨mr,pr,er⟩ := normal_front b D
    refine ⟨?_,fun i => ?_,?_,?_,(FrontHeat.splitBoth t).2,le_rfl⟩
    · rw [ml,mr,rh.mass]
    · rw [pl,pr,rh.momentum,sub_self,Pi.zero_apply]
    · rw [el,er,rh.energyFlux,sub_self]
    rw [normal_heat a,normal_heat b,add_zero]
    exact (FrontHeat.splitBoth t).1
  | @surface F a b n w t =>
    refine ⟨?_,fun i => ?_,?_,seam_heat (.surface a b n w t)⟩
    · rw [n,w,(normal_contact l x F.n F.w).1,(normal_contact r x F.n F.w).1,a,b,
        (Contact.impermeable t).1,(Contact.impermeable t).2]
    · rw [n,w,(normal_contact l x F.n F.w).2.1,(normal_contact r x F.n F.w).2.1,a,b,capillary]
      linarith only [t.jump i]
    rw [n,w,(normal_contact l x F.n F.w).2.2,(normal_contact r x F.n F.w).2.2,a,b,surfacePower]
    have ht := t.total
    rw [Contact.storage,Contact.stretch,Contact.rim] at ht
    linarith only [ht]
  | solid t =>
    refine ⟨?_,fun i => ?_,solid_total t,?_,(heating_sign t).1,le_rfl⟩
    · rw [normal_mass,normal_mass,t.mass]
    · rw [normal_momentum,normal_momentum,t.mass,Pi.zero_apply]
      linarith only [impulse_jump t i]
    rw [solid_thermal t,add_zero]
  | slide t =>
    obtain ⟨ml,mr⟩ := slide_mass t
    refine ⟨?_,fun i => ?_,slide_total t,?_,le_rfl,(slide_heat t).2⟩
    · rw [normal_mass,normal_mass,ml,mr]
    · rw [normal_momentum,normal_momentum,ml,mr,t.pressure,capillary]
      ring
    rw [normal_thermal,normal_thermal,ml,mr,zero_mul,zero_mul,zero_add,zero_add,zero_add,
      zero_add,(slide_heat t).1]

theorem load_geometry (h : Law l r x ν D c s j f e) :
    ∃ p : ℝ, (∀ i, f i = p * ν i) ∧ e = p * D := by
  cases h with
  | pass | front | solid => exact ⟨0,by simp,by simp⟩
  | @surface F _ _ _ _ _ => exact ⟨-(F.γ * F.κ),fun _ => rfl,rfl⟩
  | @slide B _ => exact ⟨-(B.γ * B.κ),fun _ => rfl,rfl⟩

theorem load_power (hn : dot ν ν = 1) (h : Law l r x ν D c s j f e) :
    e = dot f ν * D := by
  obtain ⟨p,hf,he⟩ := load_geometry h
  have hp : dot f ν = p * dot ν ν := by simp only [dot,hf,mul_sum,mul_assoc]
  rw [hp,hn,mul_one,he]

theorem load_free (hn : dot ν ν = 1) (h : Law l r x ν D c s j 0 0) :
    normal (mass r) x ν D = normal (mass l) x ν D ∧
    (∀ i, normal (momentum r i) x ν D = normal (momentum l i) x ν D) ∧
    normal (total r) x ν D = normal (total l) x ν D ∧
    normal (thermal r) x ν D - normal (thermal l) x ν D = c+s+j ∧ 0 ≤ s ∧ 0 ≤ j := by
  obtain ⟨m,p,t,q⟩ := jump hn h
  exact ⟨m,fun i => sub_eq_zero.mp (p i),sub_eq_zero.mp t,q⟩

end Kasumi.Impact.Interface
#print axioms Kasumi.Impact.Interface.seam
#print axioms Kasumi.Impact.Interface.seam_heat
#print axioms Kasumi.Impact.Interface.jump
#print axioms Kasumi.Impact.Interface.load_geometry
#print axioms Kasumi.Impact.Interface.load_power
#print axioms Kasumi.Impact.Interface.load_free
