import ImpactCrystalConvex

/-! At a purely compressed state the elastic shear term is zero.
Its second variation still controls arbitrary nonzero isochoric
rank-one perturbations, including those oblique to the material axis. -/
noncomputable section
namespace Kasumi.Impact.CrystalStability
open Coupled Interface PhaseAffine
open Finset

def outer (a b : Vec) : Mat := fun i j => a i * b j
def variation (F : Mat) (a b : Vec) (t : ℝ) : Mat := fun i j => F i j + t * outer a b i j
def jacRate (F : Mat) (a b : Vec) := contract (Solid.cofactor F) (outer a b)
def pulled (F : Mat) (a : Vec) : Vec := fun i => ∑ k, F k i * a k

def linearStrain (ν : Vec) (F : Mat) (a b : Vec) : Mat := fun i j =>
  pulled F a i * b j + pulled F a j * b i - 2 * jac F * jacRate F a b * tensor ν i j

def quadraticStrain (ν : Vec) (F : Mat) (a b : Vec) : Mat := fun i j =>
  dot a a * b i * b j - (jacRate F a b)^2 * tensor ν i j

theorem affine_jacobian (F : Mat) (a b : Vec) (t : ℝ) :
    jac (variation F a b t) = jac F + t * jacRate F a b := by
  simp [jac,variation,Matrix.det_fin_three,jacRate,contract,outer,
    Solid.cofactor,Matrix.adjugate_fin_three,Fin.sum_univ_three]
  ring

theorem expanded_gram (F : Mat) (a b : Vec) (t : ℝ) (i j : Axis) :
    gram (variation F a b t) (variation F a b t) i j =
      gram F F i j + t*(pulled F a i * b j + pulled F a j * b i) +
      t^2*(dot a a * b i * b j) := by
  simp only [gram,variation,outer,pulled,dot,mul_sum,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  ring

theorem expanded_strain (ν : Vec) (F : Mat) (a b : Vec) (t : ℝ) (i j : Axis) :
    strain ν (variation F a b t) i j = strain ν F i j +
      t * linearStrain ν F a b i j + t^2 * quadraticStrain ν F a b i j := by
  rw [strain,green,expanded_gram,affine_jacobian,strain,green,linearStrain,quadraticStrain]
  ring

theorem pulled_identity (F : Mat) (a : Vec) (i : Axis) :
    (∑ j, Solid.cofactor F i j * pulled F a j) = jac F * a i := by
  have h : (∑ k, elastic (Solid.cofactor F) F i k * a k) = jac F * a i := by
    simp [Solid.cofactor_power,eye,mul_ite,ite_mul]
  rw [←h]
  simp only [pulled,elastic,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem shear_detects {ν a b : Vec} {F : Mat} (hf : 0 < jac F) (ha : a ≠ 0)
    (hb : b ≠ 0) (hj : jacRate F a b = 0) :
    ∃ i j, linearStrain ν F a b i j ≠ 0 := by
  have hx : ∃ j, b j ≠ 0 := by
    by_contra! h
    exact hb (funext h)
  obtain ⟨j,hj'⟩ := hx
  by_contra! hn
  have hp : pulled F a j = 0 := by
    have h := hn j j
    simp only [linearStrain,hj,mul_zero,zero_mul,sub_zero] at h
    exact (mul_eq_zero.mp (show pulled F a j * b j = 0 by linarith only [h])).resolve_right hj'
  have hq (i : Axis) : pulled F a i = 0 := by
    have h := hn i j
    simp only [linearStrain,hj,hp,mul_zero,zero_mul,sub_zero,add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hj'
  apply ha
  funext i
  have h := pulled_identity F a i
  simp only [hq,mul_zero,sum_const_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hf.ne'

theorem square_nonneg (R : Mat) : 0 ≤ contract R R :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _

theorem shear_positive (ν : Vec) {a b : Vec} {F : Mat} (hf : 0 < jac F) (ha : a ≠ 0)
    (hb : b ≠ 0) (hj : jacRate F a b = 0) :
    0 < contract (linearStrain ν F a b) (linearStrain ν F a b) := by
  obtain ⟨i,j,h⟩ := shear_detects (ν:=ν) hf ha hb hj
  refine sum_pos' (fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _)
    ⟨i,mem_univ _,sum_pos' (fun _ _ => mul_self_nonneg _) ⟨j,mem_univ _,?_⟩⟩
  rw [←sq]
  exact sq_pos_of_ne_zero h

end Kasumi.Impact.CrystalStability
#print axioms Kasumi.Impact.CrystalStability.affine_jacobian
#print axioms Kasumi.Impact.CrystalStability.expanded_gram
#print axioms Kasumi.Impact.CrystalStability.expanded_strain
#print axioms Kasumi.Impact.CrystalStability.pulled_identity
#print axioms Kasumi.Impact.CrystalStability.shear_detects
#print axioms Kasumi.Impact.CrystalStability.square_nonneg
#print axioms Kasumi.Impact.CrystalStability.shear_positive
