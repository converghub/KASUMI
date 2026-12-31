import ImpactReinforcedSelected

/-! One transverse shear probe. Its volume and thermal energy are
constant for any caloric law. The quadratic and quartic coefficients
are independent of the sampled wave, stretch, shear, label and entropy. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open CrystalStability
open Rail (tilt Rig)

def polarization : Vec := ![0,1,0]
def direction : Vec := ![1,0,0]
def testShear (F : Mat) (t : ℝ) := CrystalStability.variation F polarization direction t

theorem unit_mode : dot polarization polarization = 1 ∧ dot direction direction = 1 ∧
    dot polarization direction = 0 := by
  simp [polarization,direction,dot,Fin.sum_univ_three]

variable (J G w k t : ℝ)

theorem shear_jac : jac (testShear (tilt J G) t) = J := by
  simp [testShear,affine_jacobian,Rail.Armour.volume_rate,Rail.tilt_jac,polarization,direction]

theorem shear_gram :
    gram (testShear (tilt J G) t) (testShear (tilt J G) t) =
      ![![J^2 + t^2,t,0],![t,1+G^2,G],![0,G,1]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [testShear,CrystalStability.variation,gram,tilt,polarization,direction,outer,
      Fin.sum_univ_three] <;> ring

theorem shear_mismatch : Rail.mismatch (testShear (tilt J G) t) =
    ![![t^2,t,0],![t,0,0],![0,0,0]] := by
  rw [Rail.mismatch,shear_gram,shear_jac]
  funext i j
  fin_cases i <;> fin_cases j <;> simp [Rail.target]

theorem shear_energy :
    Rail.Armour.energy w k (testShear (tilt J G) t) - Rail.Armour.energy w k (tilt J G) =
      (2*w*k)*(t^2/2 + t^4/4) := by
  rw [Rail.Armour.energy_tilt,Rail.Armour.energy,shear_mismatch,Rail.store,Rail.store,
    shear_gram,Rail.tilt_gram]
  simp [contract,Fin.sum_univ_three]
  ring

theorem shear_second :
    deriv (deriv (fun s => Rail.Armour.energy w k (testShear (tilt J G) s))) 0 = 2*w*k := by
  unfold testShear
  rw [(Rail.Armour.energy_second w k J G polarization direction).deriv]
  simp only [Rail.Armour.form,Rail.Armour.penalty,Rail.Armour.bare,Rail.tangent,Pi.sub_apply,
    contract,Fin.sum_univ_three,Rail.Armour.volume_rate]
  simp [Rail.crossRate,pulled,Rail.targetRate,polarization,direction,tilt,Fin.sum_univ_three]
  ring

def stiffness (B : Body) (x : X) := deriv (deriv (fun s => B.W (testShear (B.F x) s))) 0

theorem stiffness_actual (r : Rig) (j i : Bool) (x : X) :
    stiffness ((layers r w j).phase i) x = 2*w*r.d.k :=
  shear_second (Rail.stretchJ r j) (Rail.angle r.d x) w r.d.k

theorem stiffness_thermal (r : Rig) (j i : Bool) (x : X)
    (ρ₀ : ℝ) (u : Interface.Caloric) (s : ℝ) :
    secondVariation ((layers r w j).phase i) x ρ₀ u s polarization direction 0 =
      2*w*r.d.k := by
  let F := tilt (Rail.stretchJ r j) (Rail.angle r.d x)
  let W := Rail.Armour.energy w r.d.k
  have h₁ : Interface.Germ.rankEnergy W ρ₀⁻¹ u F s polarization direction 0 =
      fun t => W (testShear F t) + u.U (ρ₀⁻¹ * Rail.stretchJ r j) s := by
    funext t
    rw [Interface.Germ.rankEnergy,mul_zero,add_zero]
    change W (testShear F t) + u.U (ρ₀⁻¹ * jac (testShear F t)) s = _
    rw [show jac (testShear F t) = Rail.stretchJ r j from shear_jac _ _ _]
  change deriv (deriv (Interface.Germ.rankEnergy W ρ₀⁻¹ u F s polarization direction 0)) 0 = _
  rw [h₁]
  have hd : deriv (fun t => W (testShear F t) + u.U (ρ₀⁻¹ * Rail.stretchJ r j) s) =
      deriv (fun t => W (testShear F t)) := by
    funext t
    exact deriv_add_const _
  rw [hd]
  exact shear_second _ _ _ _

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.unit_mode
#print axioms Kasumi.Impact.Atlas.Reinforced.shear_jac
#print axioms Kasumi.Impact.Atlas.Reinforced.shear_gram
#print axioms Kasumi.Impact.Atlas.Reinforced.shear_mismatch
#print axioms Kasumi.Impact.Atlas.Reinforced.shear_energy
#print axioms Kasumi.Impact.Atlas.Reinforced.shear_second
#print axioms Kasumi.Impact.Atlas.Reinforced.stiffness_actual
#print axioms Kasumi.Impact.Atlas.Reinforced.stiffness_thermal
