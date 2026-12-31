import ImpactRailSystem

/-! Shifting physical pressure at fixed effective pressure changes the
momentum and total-energy currents by constant vectors. The internal-energy
current instead acquires an advected term. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Offset
open Coupled PhaseAffine
open Crossing (Profile Params Side up down)

variable (B : ℝ) (f : Profile) (p : Params) (s : Side) (D : ℝ) (x : X)

def branch : Body :=
  { Crossing.branch f p s D with
    p := fun _ => s.p - B
    e := fun z => Crossing.temp f p s z + B / Crossing.density f s z }

def region : Flow.State Bool := Film.mirror (branch B f p s D)

theorem fluid_stress (i j : Axis) :
    stress (branch B f p s D) x i j = if i = j then -(s.p-B) else 0 := by
  simp [stress,branch,Crossing.branch,elastic]

theorem momentum_shift (i : Axis) (k : Slot) :
    momentum (branch B f p s D) i k =
      fun z => momentum (Crossing.branch f p s D) i k z - if i.succ = k then B else 0 := by
  funext z
  simp only [momentum,traction]
  cases k using Fin.cases with
  | zero => simp [mass,branch]
  | succ j =>
    simp only [Fin.cases_succ,Fin.succ_inj,fluid_stress,Crossing.fluid_stress]
    simp only [mass,branch]
    split <;> ring

theorem thermal_shift (k : Slot) :
    thermal (branch B f p s D) k = fun z => thermal (Crossing.branch f p s D) k z +
      B * Fin.cases (1 : ℝ) ((Crossing.branch f p s D).v z) k := by
  funext z
  have h := Crossing.rho_pos f s z
  simp only [thermal,mass,branch,Crossing.branch]
  field_simp
  ring

theorem total_shift (k : Slot) :
    total (branch B f p s D) k = fun z => total (Crossing.branch f p s D) k z +
      if k = 0 then B else 0 := by
  funext z
  simp only [total,thermal_shift,momentum_shift,sub_mul,Finset.sum_sub_distrib]
  cases k using Fin.cases with
  | zero =>
    simp only [Fin.succ_ne_zero,if_false,if_true,Fin.cases_zero,zero_mul,
      Finset.sum_const_zero,sub_zero,mass,branch,kinetic]
    ring
  | succ j =>
    simp only [Fin.succ_ne_zero,if_false,Fin.succ_inj,Fin.cases_succ,ite_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,mass,branch,kinetic]
    ring

theorem region_smooth : Flow.smooth_all (region B f p s D) := by
  have h := Curved.region_smooth f p s D ()
  intro _ q k
  cases q with
  | mass => exact h .mass k
  | impulse i =>
    change ContDiff ℝ 1 (momentum (branch B f p s D) i k)
    rw [momentum_shift]
    exact (h (.impulse i) k).sub contDiff_const
  | energy =>
    change ContDiff ℝ 1 (total (branch B f p s D) k)
    rw [total_shift]
    exact (h .energy k).add contDiff_const
  | column | strain => exact contDiff_const (c := (0 : ℝ))
  | caloric =>
    change ContDiff ℝ 1 (thermal (branch B f p s D) k)
    rw [thermal_shift]
    refine (h .caloric k).add (contDiff_const.mul ?_)
    cases k using Fin.cases with
    | zero => exact contDiff_const (c := (1 : ℝ))
    | succ j => exact Curved.velocity_smooth f p s D j

theorem smooth : Flow.SmoothFlux (.leaf (region B f p s D)) :=
  region_smooth B f p s D

theorem regular : Regular (branch B f p s D) x := by
  have h := Crossing.regular f p s D x
  have hc (q : Flow.Qty) (k : Slot) :=
    (region_smooth B f p s D false q k).differentiable le_rfl x
  exact ⟨h.potential,h.velocity,h.deform,h.m,fun i => hc (.impulse i),hc .caloric,hc .energy⟩

theorem equations : Equations (branch B f p s D) x 0 0 := by
  have h := Crossing.equations f p s D x
  refine ⟨regular B f p s D x,h.density,h.shear,h.volume,h.continuity,fun i => ?_,?_,
    h.kinematics⟩
  · simp only [divergence,dx,momentum_shift,fderiv_sub_const]
    exact h.impulse i
  simp only [divergence,dx,total_shift,fderiv_add_const]
  exact h.energy

theorem interior : Flow.Interior (region B f p s D) x :=
  ⟨Film.mirror_system (equations B f p s D x),fun _ h => False.elim (Bool.false_ne_true h)⟩

theorem zero_work : reversible (branch B f p s D) x = 0 := by
  change -(s.p - B) * trace (grad (Crossing.branch f p s D) x) = 0
  simp only [trace,Crossing.gradient]
  simp +decide [Fin.sum_univ_three,shearGrad]

theorem zero_loss : viscosity (branch B f p s D) x = 0 :=
  Crossing.zero_loss f p s D x

theorem compression_zero : compression (region B f p s D) = 0 := by
  funext z
  simp [compression,region,Film.mirror,zero_work]

theorem drag_zero : drag (region B f p s D) = 0 := by
  funext z
  simp [drag,region,Film.mirror,PhaseDrag.heat]

theorem loss_zero (b : Bool) : loss (region B f p s D) b = 0 := by
  funext z
  simp [loss,region,Film.mirror,zero_loss]

theorem work_nice : Nice (compression (region B f p s D)) := by
  rw [compression_zero]
  exact nice continuous_const

theorem drag_nice : Nice (drag (region B f p s D)) := by
  rw [drag_zero]
  exact nice continuous_const

theorem loss_nice (b : Bool) : Nice (loss (region B f p s D) b) := by
  rw [loss_zero]
  exact nice continuous_const

theorem measurable (J : Flow.Loads Bool) :
    Flow.MeasurableHeat (.leaf (region B f p s D)) J :=
  ⟨work_nice _ _ _ _ _,drag_nice _ _ _ _ _,loss_nice _ _ _ _ _ false,
    loss_nice _ _ _ _ _ true,trivial,trivial,trivial⟩

theorem volume_zero : Flow.volumeHeat (region B f p s D) = 0 := by
  funext z
  simp [Flow.volumeHeat,Flow.fluid,Flow.solid,compression_zero,drag_zero,loss_zero]

theorem five_zero (J : Flow.Loads Bool) (φ : Scalar) :
    Flow.work (.leaf (region B f p s D)) J φ = 0 ∧
      Flow.heats (.leaf (region B f p s D)) J φ = 0 := by
  constructor
  · simp [Flow.work,Flow.component,bulk,select,compression_zero,volumeTerm,surface_leaf]
  funext i
  fin_cases i <;> simp [Flow.heats,Flow.component,Flow.fluid,Flow.solid,bulk,select,
    drag_zero,loss_zero,volumeTerm,surface_leaf]

end Kasumi.Impact.Atlas.Offset
#print axioms Kasumi.Impact.Atlas.Offset.fluid_stress
#print axioms Kasumi.Impact.Atlas.Offset.momentum_shift
#print axioms Kasumi.Impact.Atlas.Offset.thermal_shift
#print axioms Kasumi.Impact.Atlas.Offset.total_shift
#print axioms Kasumi.Impact.Atlas.Offset.region_smooth
#print axioms Kasumi.Impact.Atlas.Offset.smooth
#print axioms Kasumi.Impact.Atlas.Offset.regular
#print axioms Kasumi.Impact.Atlas.Offset.equations
#print axioms Kasumi.Impact.Atlas.Offset.interior
#print axioms Kasumi.Impact.Atlas.Offset.zero_work
#print axioms Kasumi.Impact.Atlas.Offset.zero_loss
#print axioms Kasumi.Impact.Atlas.Offset.compression_zero
#print axioms Kasumi.Impact.Atlas.Offset.drag_zero
#print axioms Kasumi.Impact.Atlas.Offset.loss_zero
#print axioms Kasumi.Impact.Atlas.Offset.work_nice
#print axioms Kasumi.Impact.Atlas.Offset.drag_nice
#print axioms Kasumi.Impact.Atlas.Offset.loss_nice
#print axioms Kasumi.Impact.Atlas.Offset.measurable
#print axioms Kasumi.Impact.Atlas.Offset.volume_zero
#print axioms Kasumi.Impact.Atlas.Offset.five_zero
