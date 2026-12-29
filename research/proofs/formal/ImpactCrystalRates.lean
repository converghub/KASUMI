import ImpactCrystalStress

/-! Differentiation at a compressed state, allowing arbitrary variation
of all three deformation components, three velocities and entropy.
The caloric mixed derivative vanishes at the two measured traces. -/
noncomputable section
namespace Kasumi.Impact.CrystalStability
open Coupled Interface PhaseAffine
open Finset

def vectorLine (v b : Vec) (t : ℝ) : Vec := fun i => v i + t * b i

def acoustic (A : Crystal) (ν : Vec) (C : ℝ) (a : Vec) : Vec :=
  fun i => C * dot ν a * ν i + A.μ * tangent ν a i

def mechanical (A : Crystal) (ν : Vec) (u : Caloric) (h v : Vec) (s : ℝ) :=
  materialEnergy A ν u h s + dot v v/2

theorem vector_zero (v b : Vec) : vectorLine v b 0 = v := by
  funext i
  simp [vectorLine]

theorem vector_derivative (v b : Vec) (i : Axis) :
    HasDerivAt (fun t => vectorLine v b t i) (b i) 0 := affine_rate _ _ _

theorem dot_derivative {f g : ℝ → Vec} {x y : Vec}
    (hf : ∀ i, HasDerivAt (fun t => f t i) (x i) 0)
    (hg : ∀ i, HasDerivAt (fun t => g t i) (y i) 0) :
    HasDerivAt (fun t => dot (f t) (g t)) (dot x (g 0) + dot (f 0) y) 0 := by
  rw [dot,dot,←sum_add_distrib]
  exact HasDerivAt.sum (u:=univ) fun i _ => (hf i).mul (hg i)

theorem vector_project (ν v b : Vec) (t : ℝ) :
    dot ν (vectorLine v b t) = dot ν v + t * dot ν b := by
  simp only [dot,vectorLine,mul_add,sum_add_distrib,mul_sum,mul_left_comm (ν _) t]

theorem kinetic_derivative (v b : Vec) :
    HasDerivAt (fun t => dot (vectorLine v b t) (vectorLine v b t)/2) (dot v b) 0 := by
  apply ((dot_derivative (vector_derivative v b) (vector_derivative v b)).div_const 2).congr_deriv
  rw [vector_zero,show dot b v = dot v b by simp [dot,mul_comm]]
  ring

variable {ν : Vec}

theorem normal_line (hn : dot ν ν = 1) (δ : ℝ) (a : Vec) (t : ℝ) :
    stretchN ν (vectorLine (offset ν δ) a t) = 1-δ + t * dot ν a := by
  rw [stretchN,vector_project,offset_dot hn]
  ring

theorem tangent_line (hn : dot ν ν = 1) (δ : ℝ) (a : Vec) (t : ℝ) (i : Axis) :
    tangent ν (vectorLine (offset ν δ) a t) i = t * tangent ν a i := by
  rw [tangent,vector_project,offset_dot hn,vectorLine,offset,tangent]
  ring

theorem shear_line (hn : dot ν ν = 1) (δ : ℝ) (a : Vec) (t : ℝ) :
    shearSq ν (vectorLine (offset ν δ) a t) = t^2 * shearSq ν a := by
  simp only [shearSq,dot,tangent_line hn,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem shear_derivative (hn : dot ν ν = 1) (δ : ℝ) (a : Vec) :
    HasDerivAt (fun t => shearSq ν (vectorLine (offset ν δ) a t)) 0 0 := by
  simp only [shear_line hn]
  apply (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (shearSq ν a)).congr_deriv
  ring

variable {A : Crystal} {u : Caloric} {δ s T C : ℝ}

theorem force_compressed (A : Crystal) (u : Caloric) (hn : dot ν ν = 1) (δ s : ℝ) (i : Axis) :
    materialForce A ν u (offset ν δ) s i = -pressure A u (1-δ) s * ν i := by
  simp only [materialForce,(offset_zero hn δ).1,(offset_zero hn δ).2.1,Pi.zero_apply,
    mul_zero,add_zero]

theorem material_energy_derivative (hn : dot ν ν = 1) (hg : Gibbs A u (1-δ) s T C 0)
    (a : Vec) (c : ℝ) :
    HasDerivAt (fun t => materialEnergy A ν u (vectorLine (offset ν δ) a t) (s+t*c))
      (dot (materialForce A ν u (offset ν δ) s) a + T*c) 0 := by
  have hs := shear_derivative hn δ a
  have he := (((hs.const_mul 2).add (hs.pow 2)).const_mul (A.μ/4))
  have hp : dot (materialForce A ν u (offset ν δ) s) a = -pressure A u (1-δ) s * dot ν a := by
    simp only [dot,force_compressed A u hn,mul_sum,mul_assoc]
  simp only [plane_energy _ A hn,normal_line hn]
  apply ((hg.first (dot ν a) c).add he).congr_deriv
  rw [hp]
  ring

theorem force_derivative (hn : dot ν ν = 1) (hg : Gibbs A u (1-δ) s T C 0)
    (a : Vec) (c : ℝ) (i : Axis) :
    HasDerivAt (fun t => materialForce A ν u (vectorLine (offset ν δ) a t) (s+t*c) i)
      (acoustic A ν C a i) 0 := by
  have ht : HasDerivAt (fun t => tangent ν (vectorLine (offset ν δ) a t) i)
      (tangent ν a i) 0 := by
    simp only [tangent_line hn]
    exact ((hasDerivAt_id' _).mul_const _).congr_deriv (one_mul _)
  have hs := (((shear_derivative hn δ a).const_add 1).const_mul A.μ).mul ht
  simp only [materialForce,normal_line hn]
  apply (((hg.stress (dot ν a) c).neg.mul_const (ν i)).add hs).congr_deriv
  rw [vector_zero,(offset_zero hn δ).2.2,acoustic]
  ring

theorem mechanical_derivative (hn : dot ν ν = 1) (hg : Gibbs A u (1-δ) s T C 0)
    (v a b : Vec) (c : ℝ) :
    HasDerivAt (fun t => mechanical A ν u (vectorLine (offset ν δ) a t)
      (vectorLine v b t) (s+t*c))
      (dot (materialForce A ν u (offset ν δ) s) a + T*c + dot v b) 0 :=
  (material_energy_derivative hn hg a c).add (kinetic_derivative v b)

end Kasumi.Impact.CrystalStability
#print axioms Kasumi.Impact.CrystalStability.vector_zero
#print axioms Kasumi.Impact.CrystalStability.vector_derivative
#print axioms Kasumi.Impact.CrystalStability.dot_derivative
#print axioms Kasumi.Impact.CrystalStability.vector_project
#print axioms Kasumi.Impact.CrystalStability.kinetic_derivative
#print axioms Kasumi.Impact.CrystalStability.normal_line
#print axioms Kasumi.Impact.CrystalStability.tangent_line
#print axioms Kasumi.Impact.CrystalStability.shear_line
#print axioms Kasumi.Impact.CrystalStability.shear_derivative
#print axioms Kasumi.Impact.CrystalStability.force_compressed
#print axioms Kasumi.Impact.CrystalStability.material_energy_derivative
#print axioms Kasumi.Impact.CrystalStability.force_derivative
#print axioms Kasumi.Impact.CrystalStability.mechanical_derivative
