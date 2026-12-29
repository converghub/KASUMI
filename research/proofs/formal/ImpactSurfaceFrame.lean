import ImpactSurfaceArea
import ImpactSurfaceNormal
import ImpactSurfaceWeak

/-! The graph metric, velocity and co-normal supply all geometric data to the jump equation. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Surface
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine

open Flow
variable (S : Sheet)

def unitNormal (y : Vec) : Vec := fun i => conormal S y i / jacobian S y
def velocity (y : Vec) := d 0 S.h y / jacobian S y

theorem curvature_force (σ : ℝ) (y : Vec) :
    potential (isotropic S σ) y = σ * curvature S y := by
  have h (i : Axis) : d i ((isotropic S σ).P i) y = σ * d i (slopeRatio S i) y :=
    (differentiate ((isotropic S σ).regular i) i y).unique
      ((differentiate (slopeRatio_smooth S i) i y).const_mul σ)
  simp only [potential,curvature,div,h,←Finset.mul_sum,mul_neg]

theorem length (y : Vec) : dot (conormal S y) (conormal S y) = (jacobian S y)^2 := by
  rw [dot,Fin.sum_univ_succAbove _ S.k,jacobian_sq]
  simp only [conormal,ins_self,ins_other,Fin.sum_univ_two,m2]
  change 1 * 1 + (-(d 1 S.h y) * -(d 1 S.h y) + -(d 2 S.h y) * -(d 2 S.h y)) = _
  ring

theorem normalize (y : Vec) : dot (unitNormal S y) (unitNormal S y) = 1 := by
  simp only [unitNormal,dot,←sq,div_pow,←Finset.sum_div]
  have h := length S y
  simp only [dot,←sq] at h
  rw [h,div_self (pow_ne_zero 2 (jacobian_pos S y).ne')]

theorem frame (y : Vec) :
    Frame (graph S) (face (graph S) y) (unitNormal S y) (velocity S y) (jacobian S y) := by
  have e : project S.k.succ (face (graph S) y) = y := project_ins _ _ _
  refine ⟨jacobian_pos S y,normalize S y,?_,?_⟩
  · intro i
    rw [spatial_level,e,unitNormal,mul_div_cancel₀ _ (jacobian_pos S y).ne']
  rw [time_level,e,velocity,mul_div_cancel₀ _ (jacobian_pos S y).ne']

end Kasumi.Impact.Atlas.Surface
#print axioms Kasumi.Impact.Atlas.Surface.curvature_force
#print axioms Kasumi.Impact.Atlas.Surface.length
#print axioms Kasumi.Impact.Atlas.Surface.normalize
#print axioms Kasumi.Impact.Atlas.Surface.frame
