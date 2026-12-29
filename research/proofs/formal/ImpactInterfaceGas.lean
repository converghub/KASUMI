import ImpactInterfaceFlux

/-! Across a fluid front only the traction and conductive flux in the
normal direction enter the jump. Tangential viscous stress and conduction
can remain active all the way to the front. -/
noncomputable section
namespace Kasumi.Impact.Interface
open Coupled Finset PhaseAffine

structure Gas (g : StiffPhase.EOS) (b : Body) (x : X) (a : NormalTrace.State Axis) (ν : Vec) :
    Prop where
  fluid : b.solid = false
  density : b.ρ x = a.ρ
  velocity : b.v x = a.v
  pressure : b.p x = FrontHeat.p g a
  energy : b.ρ x * b.e x = FrontHeat.U g a
  unloaded : b.W (b.F x) = 0
  inviscid : ∀ i, force b x ν i = -b.p x * ν i
  adiabatic : dot ν (b.q x) = 0

variable {g : StiffPhase.EOS} {b : Body} {x : X} {a : NormalTrace.State Axis} {ν : Vec}

theorem toGas (h : Seam.Gas g b x a) (n : Vec) : Gas g b x a n := by
  refine ⟨h.fluid,h.density,h.velocity,h.pressure,h.energy,h.unloaded,fun i => ?_,?_⟩
  · rw [gas_force h,h.pressure]
  simp [h.adiabatic,dot]

theorem normal_heat (h : Gas g b x a ν) (D : ℝ) :
    normal (thermal b) x ν D = FrontHeat.flux g ν D a := by
  rw [thermal_relative,Seam.relative,h.adiabatic,h.velocity,h.energy,add_zero]
  rfl

theorem normal_front (h : Gas g b x a ν) (D : ℝ) :
    normal (mass b) x ν D = NormalTrace.j ν D a ∧
    (∀ i, normal (momentum b i) x ν D = NormalTrace.j ν D a*a.v i + FrontHeat.p g a*ν i) ∧
    normal (total b) x ν D =
      (NormalTrace.u ν a-D)*FrontHeat.E g a + FrontHeat.p g a*NormalTrace.u ν a := by
  have hr : rate b x ν D = NormalTrace.j ν D a := by rw [rate,h.density,h.velocity]; rfl
  refine ⟨(normal_mass _ _ _ _).trans hr,fun i => ?_,?_⟩
  · rw [normal_momentum,hr,h.velocity,h.inviscid,h.pressure]
    ring
  have hw : dot (force b x ν) (b.v x) = -FrontHeat.p g a * NormalTrace.u ν a := by
    simp only [dot,h.inviscid,h.pressure,h.velocity,NormalTrace.u,mul_sum,mul_assoc]
  rw [normal_total,hw,h.unloaded,h.adiabatic,rate,kinetic,h.velocity,FrontHeat.E,←h.energy,
    h.density]
  change _ = (dot ν a.v-D)*(a.ρ*b.e x + a.ρ*(∑ i, a.v i^2)/2) + FrontHeat.p g a*dot ν a.v
  unfold NormalTrace.u dot
  ring

end Kasumi.Impact.Interface
#print axioms Kasumi.Impact.Interface.toGas
#print axioms Kasumi.Impact.Interface.normal_heat
#print axioms Kasumi.Impact.Interface.normal_front
