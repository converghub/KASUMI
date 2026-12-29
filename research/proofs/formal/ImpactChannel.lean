import ImpactFlux
import ImpactPulseMach
import ImpactSolidMotion
import ImpactWedge
import ImpactScatter

/-! One set of traces for mass, all three components of momentum,
total energy and the derived thermal budget. -/
noncomputable section
namespace Kasumi.Impact
open Coupled Wedge MeasureTheory

inductive Channel
| density
| impulse (i : Axis)
| energy
| caloric

namespace Channel

def flow (j : Channel) (B : Body) : Current :=
  match j with
  | .density => mass B
  | .impulse i => momentum B i
  | .energy => total B
  | .caloric => thermal B

def weight (j : Channel) : ℝ := match j with
  | .caloric => 1
  | _ => 0

end Channel

structure Interior (B : Body) (z : X) : Prop where
  equations : Equations B z 0 0
  loss : viscosity B z = 0

structure Smooth (B : Body) : Prop where
  interior : ∀ z, Interior B z
  flux : ∀ j : Channel, ∀ k, ContDiff ℝ 1 (j.flow B k)

variable {B L R : Body} {z : X}

namespace Interior

theorem differentiable (h : Interior B z) (j : Channel) (i : Slot) :
    DifferentiableAt ℝ (j.flow B i) z := by
  cases j with
  | density => exact h.equations.m i
  | impulse l => exact h.equations.p l i
  | energy => exact h.equations.e i
  | caloric => exact h.equations.u i

theorem div (h : Interior B z) (j : Channel) :
    divergence (j.flow B) z = j.weight * reversible B z := by
  cases j with
  | density => simpa only [Channel.weight,zero_mul] using h.equations.continuity
  | impulse i => simpa [Channel.weight] using h.equations.impulse i
  | energy => simpa only [Channel.weight,zero_mul] using h.equations.energy
  | caloric => simpa [h.loss,Channel.weight] using (exact_rate h.equations).1

theorem test {φ : Scalar} (h : Interior B z) (j : Channel)
    (hp : ContDiff ℝ 1 φ) :
    divergence (Wedge.test φ (j.flow B)) z =
      Wedge.work φ (j.flow B) z + j.weight * (φ z * reversible B z) := by
  have h' (k : Slot) : dx k (Wedge.test φ (j.flow B) k) z =
      φ z * dx k (j.flow B k) z + j.flow B k z * dx k φ z :=
    Chart.product (hp.differentiable le_rfl z) (h.differentiable j k) k
  rw [divergence]
  simp only [h',Finset.sum_add_distrib,←Finset.mul_sum]
  change φ z * divergence (j.flow B) z + _ = _
  rw [h.div]
  unfold Wedge.work
  ring

end Interior

namespace Smooth

theorem of_layer {ρ u P : ℝ} {w : Scalar} (h : Layer B ρ u P w)
    (hg : (∀ k, ContDiff ℝ 1 (mass B k)) ∧ (∀ i k, ContDiff ℝ 1 (momentum B i k)) ∧
      (∀ k, ContDiff ℝ 1 (total B k)) ∧ (∀ k, ContDiff ℝ 1 (thermal B k))) :
    Smooth B := by
  refine ⟨fun z => ⟨h.equations z,h.visc z⟩,fun j => ?_⟩
  cases j with
  | density => exact hg.1
  | impulse i => exact hg.2.1 i
  | energy => exact hg.2.2.1
  | caloric => exact hg.2.2.2

end Smooth

theorem fluid_smooth (a : Fluid) {u : ℝ} {w : Scalar} (hw : Pulse.Carried u w) :
    Smooth (Pulse.branch a u w) := Smooth.of_layer (Pulse.branch_layer a hw)
      (Pulse.smooth a.g a.density a.P_pos hw)

theorem solid_smooth (a : Solid.Material) {v : ℝ} (h : v < a.c) :
    Smooth (Solid.body a v) := Smooth.of_layer (Solid.layer a h) (Solid.smooth a v)

namespace Transfer

theorem jump_rate {s c q : ℝ} (h : Transfer L R s c q z) (j : Channel) :
    through (j.flow R) s z - through (j.flow L) s z = j.weight * (c+q) := by
  cases j with
  | density => simp [Channel.flow,Channel.weight,h.jump.mass_eq]
  | impulse i => simp [Channel.flow,Channel.weight,h.jump.momentum_eq]
  | energy => simp [Channel.flow,Channel.weight,h.jump.total_eq]
  | caloric => simpa only [Channel.weight,one_mul] using h.thermal_eq

end Transfer

theorem carry {s : ℝ} (h : Fan.Match L R z) : Transfer L R s 0 0 z := by
  obtain ⟨j,t,_⟩ := Fan.pass h s
  exact ⟨j,by rw [t,sub_self,zero_add],le_rfl⟩

theorem flat (B : Body) (s : ℝ) (z : X) : Transfer B B s 0 0 z :=
  carry ⟨rfl,rfl,rfl,rfl⟩

theorem incoming {a : Fluid} {u : ℝ} {x y : Scalar} (e : x z = y z) :
    Fan.Match (Pulse.branch a u x) (Pulse.branch a u y) z := by
  refine ⟨?_,rfl,rfl,rfl⟩
  have h : stress (Pulse.branch a u x) z = stress (Pulse.branch a u y) z := by
    funext i j
    rw [Pulse.branch,Pulse.branch,Pulse.stress_eq,Pulse.stress_eq]
  unfold Seam.state
  rw [h]
  simp only [Pulse.branch,Pulse.body,e]

end Kasumi.Impact
#print axioms Kasumi.Impact.Interior.differentiable
#print axioms Kasumi.Impact.Interior.div
#print axioms Kasumi.Impact.Interior.test
#print axioms Kasumi.Impact.Smooth.of_layer
#print axioms Kasumi.Impact.fluid_smooth
#print axioms Kasumi.Impact.solid_smooth
#print axioms Kasumi.Impact.Transfer.jump_rate
#print axioms Kasumi.Impact.carry
#print axioms Kasumi.Impact.flat
#print axioms Kasumi.Impact.incoming
