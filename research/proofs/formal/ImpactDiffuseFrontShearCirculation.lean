import ImpactDiffuseFrontShearCarrier
import ImpactDiffuseFrontShearTraces

/-!
Projected signed vorticity current. Its time component is the actual Eulerian curl in the y
direction. Its axial flux contains both advection and the normal gradient of the transverse
Cauchy traction. The latter cannot in general be dropped.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (j : Bool) (x : X)

def vortex (b : Body) (k : Slot) (z : X) :=
  if k = 0 then curl b z 1
  else if k = 1 then b.v z 0*curl b z 1 + Interface.volume b z * dx 1 (traction b 2 1) z
  else 0

def fastCurl (t : ℝ) := -D.c*(deriv P.plus.value t / fast D)
def slowCurl (t : ℝ) := D.c*(deriv P.minus.value t / slow D)

theorem fast_density :
    amount D j (fast D) (fastCurl D P) x = D.c*dx 1 (signal D j (fast D) P.plus) x := by
  rw [amount,fastCurl,signal_space]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem slow_density :
    amount D j (slow D) (slowCurl D P) x = -D.c*dx 1 (signal D j (slow D) P.minus) x := by
  rw [amount,slowCurl,signal_space]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem tilt_stress : traction (body D P j) 2 1 x = D.k*tilt D P j x := by
  change stress (body D P j) x 2 0 = _
  rw [axial_stress,if_neg (by decide),zero_add]
  rfl

theorem stress_gradient :
    dx 1 (traction (body D P j) 2 1) x = D.k*dx 1 (tilt D P j) x := by
  have hd := along ((traction_regular D P j 2 1).differentiable le_rfl x) 1
  simp only [tilt_stress] at hd
  exact hd.unique ((along ((tilt_regular D P j).differentiable le_rfl x) 1).const_mul D.k)

theorem current_flux :
    vortex (body D P j) 1 x = dx 0 (velocityZ D P j) x := by
  rw [vortex,if_neg (by decide),if_pos rfl,volume_eq,stress_gradient,classical_curl]
  change velocity D j 0 * -dx 1 (velocityZ D P j) x +
    stretchX D j * (D.k * dx 1 (tilt D P j) x) = _
  linarith only [dynamic D P j x]

theorem decomposition (k : Slot) :
    vortex (body D P j) k x =
      carrier D (fast D) (fastCurl D P) j k x + carrier D (slow D) (slowCurl D P) j k x := by
  have h : (body D P j).v x 0 = D.speed+D.m*stretchX D j := rfl
  fin_cases k <;>
    simp +decide [carrier,transportCurrent,direction,basis,Pi.single_apply,fast_density,
      slow_density,vortex,classical_curl,gradient,volume_eq,stress_gradient,h,tilt_dx,
      velocityZ_dx,propagation]
  · ring
  unfold fast slow Regime.k
  ring

theorem weak_vorticity :
    Weak (readout (halves D) (fun b => vortex (body D P b))) 0 := by
  have hp : Continuous (fastCurl D P) :=
    continuous_const.mul ((P.plus.regular.continuous_deriv le_rfl).div_const _)
  have hm : Continuous (slowCurl D P) :=
    continuous_const.mul ((P.minus.regular.continuous_deriv le_rfl).div_const _)
  have hr := add_weak (transmission D _ _ (fast_pos D) hp) (transmission D _ _ (slow_pos D) hm)
  have h : readout (halves D) (fun b => vortex (body D P b)) =
      fun k z => readout (halves D) (carrier D (fast D) (fastCurl D P)) k z +
        readout (halves D) (carrier D (slow D) (slowCurl D P)) k z :=
    funext fun k => funext fun z => decomposition D P _ z k
  rw [h]
  exact hr

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.fast_density
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.slow_density
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.tilt_stress
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.stress_gradient
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.current_flux
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.decomposition
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.weak_vorticity
