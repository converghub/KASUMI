import ImpactDiffuseFrontShearExperiment

/-!
Normal characteristics at the actual sheared states. The eighteen rows, including pressure
work in the thermal balance, are linearized on compatible axial variations of the first
column, velocity and entropy. The wave amplitudes cancel in the kernel condition.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (j : Bool) (x : X)

open Interface (Caloric)
open Interface.Germ (Agrees)
open Calorimetry (law)

variable {u : Caloric} {G : Plane → ℝ} (S : ℝ)

theorem actual_row (ha : Agrees (caloric D) u (fiber D P j x 0) (ent D j (x 2)))
    (q : Flow.Qty) (k : Slot) :
    Flow.row (frozen D u (fiber D P j x) (motion D P j x) (ent D j (x 2))) q k 0 =
      Flow.row (body D P j) q k x := by
  have hp := trace_pressure D (fiber D P j x) (stretch_pos D j) ha
  have he := (Interface.Germ.agrees_value ha).trans (chart D _ _)
  cases q <;> cases k using Fin.cases <;>
    simp only [Flow.row,Flow.solidOnly,Piola.column,Piola.evolution,thermal,mass,
      total,momentum,traction,stress,kinetic,Fin.cases_zero,Fin.cases_succ,frozen,body,
      DiffuseFront.body,hp,he,exp_ent,if_true,zero_mul,mul_zero] <;> rfl

theorem calibrated_flux (hg : law (DiffuseFront.experiment D) G) (q : Flow.Qty) :
    Interface.normal (Flow.row (body D P j) q) x ν S =
      fluxX D (alternative hg) (fiber D P j x) (motion D P j x) (ent D j (x 2)) S q := by
  rw [←physical_flux D _ _ _ _ S 0 (stretch_pos D j) q]
  have ha : Agrees (caloric D) (alternative hg) (fiber D P j x 0) (ent D j (x 2)) :=
    material_germ D j x hg
  simp only [Interface.normal,actual_row D P j x ha]

theorem kernel (hg : law (DiffuseFront.experiment D) G) (a b : Vec) (c : ℝ) :
    planeKernel D (alternative hg) (fiber D P j x) (motion D P j x) (ent D j (x 2)) S a b c ↔
    planeKernel D (alternative hg) (columnX D j) (velocity D j) (ent D j (x 2)) S a b c := by
  rw [kernel_iff D (fiber D P j x) _ _ _ _ _ _ (stretch_pos D j) (material_germ D j x hg),
    kernel_iff D _ _ _ _ _ _ _ (stretch_pos D j) (material_germ D j x hg)]
  rfl

def mode (u : Caloric) (j : Bool) (x : X) :=
  characteristic D u (fiber D P j x) (motion D P j x) (ent D j (x 2))

theorem equivalent (hg : law (DiffuseFront.experiment D) G) :
    mode D P (alternative hg) j x S ↔ wave D (alternative hg) j x S := by
  simp only [mode,wave,characteristic,kernel D P j x S hg]

theorem shear_modes (hg : law (DiffuseFront.experiment D) G) :
    mode D P (alternative hg) j x (propagation D j (fast D)) ∧
    mode D P (alternative hg) j x (propagation D j (slow D)) := by
  have he (l : ℝ) :
      crossingX (fiber D P j x) (motion D P j x) (propagation D j l) = D.m-l := by
    change (D.speed+D.m*stretchX D j - (D.speed+stretchX D j*l))/stretchX D j = _
    rw [div_eq_iff (stretch_pos D j).ne']
    ring
  constructor <;>
    refine polarized D _ _ _ _ (stretch_pos D j) (material_germ D j x hg) 2 ?_ <;>
    rw [he,acoustic,if_neg (by decide),Regime.k]
  · unfold fast
    ring
  unfold slow
  ring

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.actual_row
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.calibrated_flux
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.kernel
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.equivalent
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.shear_modes
