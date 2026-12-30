import ImpactDiffuseFrontShearSymbol

/-!
First-family Lax ordering for the normal symbol at the sheared states. Both shear speeds are
positive relative to the front on each side, with the material normal speed strictly between
them. No assertion of stability to oblique perturbations is made.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (j : Bool) (x : X)

open Interface (Caloric)
open Calorimetry (law)

def relativeMach (x : X) :=
  ((body D P j).v x 0 - D.speed) /
    (stretchX D j * Real.sqrt (normalStiffness D (fiber D P j x)))

theorem normal_mach : relativeMach D P j x = speedRatio D j := rfl

theorem shear_order :
    D.speed < propagation D j (slow D) ∧
    propagation D j (slow D) < (body D P j).v x 0 ∧
    (body D P j).v x 0 < propagation D j (fast D) := by
  change _ ∧ propagation D j (slow D) < D.speed + D.m*stretchX D j ∧
    D.speed + D.m*stretchX D j < propagation D j (fast D)
  refine ⟨overtakes D j _ (slow_pos D),?_⟩
  unfold propagation slow fast
  constructor <;> nlinarith only [mul_pos (stretch_pos D j) D.c_pos]

structure Ordered (u : Caloric) : Prop where
  incident : ∀ z, relativeMach D P false z = D.mach
  transmitted : ∀ z, relativeMach D P true z < 1
  acoustic : leading D true < D.speed
  ahead : ∀ z S, mode D P u false z S → D.speed < S
  behind : ∀ z, mode D P u true z (leading D true)
  rest : ∀ z S, mode D P u true z S → S = leading D true ∨ D.speed < S
  simple : ∀ z a b c, planeKernel D u (fiber D P true z) (motion D P true z)
      (ent D true (z 2)) (leading D true) a b c →
    c = 0 ∧ (∀ i, i ≠ 0 → a i = 0) ∧
    ∀ i, b i = Real.sqrt (normalStiffness D (fiber D P true z)) * a i
  transverse : ∀ b z, mode D P u b z (propagation D b (fast D)) ∧
    mode D P u b z (propagation D b (slow D))

theorem ordering {G : Plane → ℝ} (hg : law (DiffuseFront.experiment D) G) :
    Ordered D P (alternative hg) := by
  obtain ⟨hu,_,hd,hl,hs⟩ := first_shock D hg
  refine ⟨fun _ => hu,fun _ => hd,hl,
    fun z S hw => (hs z).1 S ((equivalent D P false z S hg).mp hw),
    fun z => (equivalent D P true z _ hg).mpr (hs z).2.1,
    fun z S hw => (hs z).2.2.1 S ((equivalent D P true z S hg).mp hw),
    fun z a b c hw => ?_,fun b z => shear_modes D P b z hg⟩
  exact (hs z).2.2.2 a b c ((kernel D P true z _ hg a b c).mp hw)

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.normal_mach
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.shear_order
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.ordering
