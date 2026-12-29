import CoupledSeams

/-! Spatial contractions of the actual currents, in a moving frame.
Both stresses point in the same normal direction. A jump is right minus left. -/
noncomputable section
namespace Kasumi.Impact.Interface
open Coupled Finset PhaseAffine

def normal (C : Current) (x : X) (ν : Vec) (D : ℝ) :=
  (∑ j : Axis, ν j * C j.succ x) - D * C 0 x

def rate (b : Body) (x : X) (ν : Vec) (D : ℝ) := b.ρ x * (dot ν (b.v x) - D)
def force (b : Body) (x : X) (ν : Vec) : Vec := fun i => dot (stress b x i) ν

theorem normal_add (A B : Current) (x : X) (ν : Vec) (D : ℝ) :
    normal (fun k y => A k y + B k y) x ν D = normal A x ν D + normal B x ν D := by
  simp only [normal,mul_add,sum_add_distrib]
  ring

theorem normal_sub (A B : Current) (x : X) (ν : Vec) (D : ℝ) :
    normal (fun k y => A k y - B k y) x ν D = normal A x ν D - normal B x ν D := by
  simp only [normal,mul_sub,sum_sub_distrib]
  ring

theorem normal_mul (A : Current) (g : Scalar) (x : X) (ν : Vec) (D : ℝ) :
    normal (fun k y => A k y * g y) x ν D = normal A x ν D * g x := by
  simp only [normal,sub_mul,sum_mul,mul_assoc]

theorem normal_sum {I : Type*} [Fintype I] (A : I → Current) (x : X) (ν : Vec) (D : ℝ) :
    normal (fun k y => ∑ i, A i k y) x ν D = ∑ i, normal (A i) x ν D := by
  simp only [normal,mul_sum,sum_sub_distrib]
  rw [sum_comm]

theorem normal_mass (b : Body) (x : X) (ν : Vec) (D : ℝ) :
    normal (mass b) x ν D = rate b x ν D := by
  simp only [normal,mass,Fin.cases_succ,Fin.cases_zero,mul_one,rate,dot,mul_sub,mul_sum,
    mul_left_comm (ν _) (b.ρ x),mul_comm D (b.ρ x)]

theorem normal_traction (b : Body) (x : X) (ν : Vec) (D : ℝ) (i : Axis) :
    normal (traction b i) x ν D = force b x ν i := by
  simp only [normal,traction,Fin.cases_succ,Fin.cases_zero,mul_zero,sub_zero,force,dot,
    mul_comm (ν _)]

theorem normal_momentum (b : Body) (x : X) (ν : Vec) (D : ℝ) (i : Axis) :
    normal (momentum b i) x ν D = rate b x ν D * b.v x i - force b x ν i := by
  unfold momentum
  rw [normal_sub,normal_mul,normal_mass,normal_traction]

theorem normal_thermal (b : Body) (x : X) (ν : Vec) (D : ℝ) :
    normal (thermal b) x ν D = rate b x ν D * b.e x + dot ν (b.q x) := by
  unfold thermal
  rw [normal_add,normal_mul,normal_mass]
  simp only [normal,Fin.cases_succ,Fin.cases_zero,mul_zero,sub_zero,dot]

theorem thermal_relative (b : Body) (x : X) (ν : Vec) (D : ℝ) :
    normal (thermal b) x ν D = Seam.relative b x ν D := by
  rw [normal_thermal,Seam.relative,rate]
  ring

theorem normal_total (b : Body) (x : X) (ν : Vec) (D : ℝ) :
    normal (total b) x ν D = rate b x ν D * (b.e x + b.W (b.F x) + kinetic b x) +
      dot ν (b.q x) - dot (force b x ν) (b.v x) := by
  have he : total b = fun k y => thermal b k y + mass b k y * (b.W (b.F y) + kinetic b y) -
      ∑ i, traction b i k y * b.v y i :=
    funext fun k => funext fun y => total_formula b k y
  rw [he,normal_sub,normal_add,normal_thermal,normal_mul,normal_mass,
    normal_sum (fun i k y => traction b i k y * b.v y i)]
  simp only [normal_mul,normal_traction,dot]
  ring

theorem normal_contact (b : Body) (x : X) (ν w : Vec) :
    normal (mass b) x ν (dot ν w) = Contact.mass ν w (Seam.state b x) ∧
    (∀ i, normal (momentum b i) x ν (dot ν w) = Contact.momentum ν w (Seam.state b x) i) ∧
    normal (total b) x ν (dot ν w) = Contact.energy ν w (Seam.state b x) := by
  refine ⟨normal_mass _ _ _ _,normal_momentum _ _ _ _,?_⟩
  rw [normal_total,show kinetic b x = dot (b.v x) (b.v x) / 2 by simp [kinetic,dot,pow_two]]
  rfl

theorem frame_speed {ν : Vec} (hn : dot ν ν = 1) (D : ℝ) : dot ν (D • ν) = D := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,mul_left_comm (ν _) D,←mul_sum]
  exact (congrArg (D * ·) hn).trans (mul_one _)

theorem gas_force {g : StiffPhase.EOS} {b : Body} {x : X} {a : NormalTrace.State Axis}
    (h : Seam.Gas g b x a) (ν : Vec) (i : Axis) :
    force b x ν i = -FrontHeat.p g a * ν i := by
  simp [force,dot,h.inviscid,h.pressure,ite_mul]

theorem normal_gas {g : StiffPhase.EOS} {b : Body} {x : X} {a : NormalTrace.State Axis}
    (h : Seam.Gas g b x a) (ν : Vec) (D : ℝ) :
    normal (mass b) x ν D = NormalTrace.j ν D a ∧
    (∀ i, normal (momentum b i) x ν D = NormalTrace.j ν D a*a.v i + FrontHeat.p g a*ν i) ∧
    normal (total b) x ν D =
      (NormalTrace.u ν a-D)*FrontHeat.E g a + FrontHeat.p g a*NormalTrace.u ν a := by
  have hr : rate b x ν D = NormalTrace.j ν D a := by rw [rate,h.density,h.velocity]; rfl
  refine ⟨(normal_mass _ _ _ _).trans hr,fun i => ?_,?_⟩
  · rw [normal_momentum,hr,h.velocity,gas_force h]
    ring
  have hw : dot (force b x ν) (b.v x) = -FrontHeat.p g a * NormalTrace.u ν a := by
    simp only [dot,gas_force h,h.velocity,NormalTrace.u,mul_sum,mul_assoc]
  rw [normal_total,hw,h.unloaded,h.adiabatic,
    show dot ν (0 : Vec) = 0 by simp [dot], rate,kinetic,h.velocity,FrontHeat.E,←h.energy,
    h.density]
  change _ = (dot ν a.v-D)*(a.ρ*b.e x + a.ρ*(∑ i, a.v i^2)/2) + FrontHeat.p g a*dot ν a.v
  unfold NormalTrace.u dot
  ring

end Kasumi.Impact.Interface
#print axioms Kasumi.Impact.Interface.normal_add
#print axioms Kasumi.Impact.Interface.normal_sub
#print axioms Kasumi.Impact.Interface.normal_mul
#print axioms Kasumi.Impact.Interface.normal_sum
#print axioms Kasumi.Impact.Interface.normal_mass
#print axioms Kasumi.Impact.Interface.normal_traction
#print axioms Kasumi.Impact.Interface.normal_momentum
#print axioms Kasumi.Impact.Interface.normal_thermal
#print axioms Kasumi.Impact.Interface.thermal_relative
#print axioms Kasumi.Impact.Interface.normal_total
#print axioms Kasumi.Impact.Interface.normal_contact
#print axioms Kasumi.Impact.Interface.frame_speed
#print axioms Kasumi.Impact.Interface.gas_force
#print axioms Kasumi.Impact.Interface.normal_gas
