import ImpactCrystalPlane

/-! Exact reduction of the original three-dimensional stored energy and
its Piola stress to the vector-valued plane subsystem. The tangential
part of the traction is nonlinear away from the compressed states. -/
noncomputable section
namespace Kasumi.Impact.CrystalStability
open Coupled Interface PhaseAffine
open Finset

def materialEnergy (A : Crystal) (ν : Vec) (u : Caloric) (h : Vec) (s : ℝ) :=
  stored A ν (plane ν h) + u.U (jac (plane ν h)) s

def materialForce (A : Crystal) (ν : Vec) (u : Caloric) (h : Vec) (s : ℝ) : Vec :=
  fun i => -pressure A u (stretchN ν h) s * ν i +
    A.μ * (1 + shearSq ν h) * tangent ν h i

variable {ν : Vec} (h : Vec)

theorem tensor_projection (hn : dot ν ν = 1) :
    contract (strain ν (plane ν h)) (tensor ν) = shearSq ν h := by
  have e (i : Axis) : (∑ j, strain ν (plane ν h) i j * tensor ν i j) =
      ν i * dot (strain ν (plane ν h) i) ν := by
    simp only [tensor,dot,mul_sum,mul_left_comm (ν i)]
  simp only [contract,e,plane_strain_normal hn,mul_add,sum_add_distrib,
    mul_left_comm (ν _) (shearSq ν h),←mul_sum]
  rw [show (∑ i, ν i * tangent ν h i) = 0 from tangent_dot hn h,
    show (∑ i, ν i * ν i) = 1 from hn,zero_add,mul_one]

theorem tangent_projection (hn : dot ν ν = 1) :
    contract (strain ν (plane ν h)) (outer (tangent ν h) ν) = shearSq ν h := by
  have e (i : Axis) : (∑ j, strain ν (plane ν h) i j * outer (tangent ν h) ν i j) =
      tangent ν h i * dot (strain ν (plane ν h) i) ν := by
    simp only [outer,dot,mul_sum,mul_left_comm (tangent ν h i)]
  have r (i : Axis) : tangent ν h i * (tangent ν h i + shearSq ν h * ν i) =
      tangent ν h i * tangent ν h i + shearSq ν h * (ν i * tangent ν h i) := by ring
  simp only [contract,e,plane_strain_normal hn,r,sum_add_distrib,←mul_sum]
  rw [show (∑ i, ν i * tangent ν h i) = 0 from tangent_dot hn h,mul_zero,add_zero]
  rfl

theorem strain_square (hn : dot ν ν = 1) :
    contract (strain ν (plane ν h)) (strain ν (plane ν h)) =
      2 * shearSq ν h + (shearSq ν h)^2 := by
  let R := strain ν (plane ν h)
  let S := outer (tangent ν h) ν
  have r (i j : Axis) : R i j * R i j =
      R i j * S i j + R j i * S j i + shearSq ν h * (R i j * tensor ν i j) := by
    have e : R i j = S i j + S j i + shearSq ν h * tensor ν i j := plane_strain hn h i j
    rw [show R j i = R i j from strain_symm _ _ _ _,e]
    ring
  have hs : (∑ i, ∑ j, R j i * S j i) = contract R S := sum_comm
  change contract R R = _
  rw [contract]
  simp only [r,sum_add_distrib,←mul_sum,hs]
  change contract R S + contract R S + shearSq ν h * contract R (tensor ν) = _
  rw [show contract R S = _ from tangent_projection h hn,
    show contract R (tensor ν) = _ from tensor_projection h hn]
  ring

theorem stretched_normal (hn : dot ν ν = 1) (i : Axis) :
    dot (stretch (plane ν h) (strain ν (plane ν h)) i) ν =
      tangent ν h i + shearSq ν h * ν i + h i * shearSq ν h := by
  let R := strain ν (plane ν h)
  have hc : (∑ k, ν k * dot (R k) ν) = shearSq ν h := by
    rw [←tensor_projection h hn]
    simp only [R,contract,dot,tensor,mul_sum,mul_left_comm (ν _)]
  have e : dot (stretch (plane ν h) R i) ν =
      ∑ k, plane ν h i k * dot (R k) ν := by
    simp only [stretch,dot,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  rw [e]
  simp only [plane,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
  rw [hc,show (∑ k, eye i k * dot (R k) ν) = dot (R i) ν by simp [eye,ite_mul]]
  rw [show dot (R i) ν = _ from plane_strain_normal hn h i]

variable (A : Crystal)

theorem plane_energy (hn : dot ν ν = 1) (u : Caloric) (s : ℝ) :
    materialEnergy A ν u h s = energy A u (stretchN ν h) s +
      A.μ/4 * (2*shearSq ν h + (shearSq ν h)^2) := by
  rw [materialEnergy,stored,plane_jac,strain_square h hn,energy]
  ring

theorem plane_traction (hn : dot ν ν = 1) (d z s : ℝ) (i : Axis) :
    materialForce A ν (modified A d z) h s i =
      dot (piola A ν (plane ν h) i) ν +
        deriv (fun t => (modified A d z).U t s) (jac (plane ν h)) * ν i := by
  have e : dot (piola A ν (plane ν h) i) ν =
      modulus A ν (plane ν h) * dot (Solid.cofactor (plane ν h) i) ν +
      A.μ * dot (stretch (plane ν h) (strain ν (plane ν h)) i) ν := by
    simp only [dot,piola,add_mul,sum_add_distrib,mul_sum,mul_assoc]
  rw [materialForce,e,plane_cofactor,stretched_normal h hn i,modulus,tensor_projection h hn,
    plane_jac,pressure_formula,load,(volume_deriv A d z _ s).deriv,theta,stretchN,tangent]
  ring

end Kasumi.Impact.CrystalStability
#print axioms Kasumi.Impact.CrystalStability.tensor_projection
#print axioms Kasumi.Impact.CrystalStability.tangent_projection
#print axioms Kasumi.Impact.CrystalStability.strain_square
#print axioms Kasumi.Impact.CrystalStability.stretched_normal
#print axioms Kasumi.Impact.CrystalStability.plane_energy
#print axioms Kasumi.Impact.CrystalStability.plane_traction
