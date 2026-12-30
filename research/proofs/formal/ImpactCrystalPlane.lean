import ImpactCrystalRankOne

/-! Plane strain increments of the form h ⊗ ν with a vector h of three
independent components. Neither the normal nor tangential components of
h are frozen. -/
noncomputable section
namespace Kasumi.Impact.CrystalStability
open Coupled Interface PhaseAffine
open Finset

def plane (ν h : Vec) : Mat := fun i j => eye i j + h i * ν j
def stretchN (ν h : Vec) := 1 + dot ν h
def tangent (ν h : Vec) : Vec := fun i => h i - dot ν h * ν i
def offset (ν : Vec) (δ : ℝ) : Vec := fun i => -δ * ν i
def shearSq (ν h : Vec) := dot (tangent ν h) (tangent ν h)

theorem plane_jac (ν h : Vec) : jac (plane ν h) = stretchN ν h := by
  simp +decide [jac,plane,Matrix.det_fin_three,eye,stretchN,dot,Fin.sum_univ_three]
  ring

theorem plane_cofactor (ν h : Vec) (i : Axis) :
    dot (Solid.cofactor (plane ν h) i) ν = ν i := by
  fin_cases i <;> simp +decide [dot,Solid.cofactor,plane,eye,Matrix.adjugate_fin_three,
    Fin.sum_univ_three] <;> ring

theorem plane_gram (ν h : Vec) (i j : Axis) :
    gram (plane ν h) (plane ν h) i j =
      eye i j + h i * ν j + h j * ν i + dot h h * tensor ν i j := by
  have e (k : Axis) : plane ν h k i * plane ν h k j =
      eye k i * eye k j + eye k i * (h k * ν j) + eye k j * (h k * ν i) +
        h k * h k * tensor ν i j := by
    rw [plane,plane,tensor]
    ring
  simp only [gram,e,sum_add_distrib,←sum_mul]
  simp [eye,ite_mul,dot,eq_comm (a:=j)]

variable {ν : Vec}

theorem tangent_dot (hn : dot ν ν = 1) (h : Vec) : dot ν (tangent ν h) = 0 := by
  simp only [dot,tangent,mul_sub,sum_sub_distrib,
    mul_left_comm (ν _) (∑ i, ν i * h i),←mul_sum]
  rw [show (∑ i, ν i * ν i) = 1 from hn,mul_one,sub_self]

theorem tangent_square (hn : dot ν ν = 1) (h : Vec) :
    shearSq ν h = dot h h - dot ν h ^ 2 := by
  have e (i : Axis) : tangent ν h i * tangent ν h i =
      h i*h i - 2 * dot ν h * (ν i*h i) + (dot ν h)^2 * (ν i*ν i) := by
    rw [tangent]
    ring
  unfold shearSq
  rw [dot]
  simp only [e,sum_add_distrib,sum_sub_distrib,←mul_sum]
  rw [show (∑ i, ν i * ν i) = 1 from hn]
  unfold dot
  ring

theorem plane_strain (hn : dot ν ν = 1) (h : Vec) (i j : Axis) :
    strain ν (plane ν h) i j = tangent ν h i * ν j + tangent ν h j * ν i +
      shearSq ν h * tensor ν i j := by
  rw [strain,green,plane_gram,plane_jac,stretchN,tangent_square hn,tensor,tangent,tangent]
  ring

theorem plane_strain_normal (hn : dot ν ν = 1) (h : Vec) (i : Axis) :
    dot (strain ν (plane ν h) i) ν = tangent ν h i + shearSq ν h * ν i := by
  have e (j : Axis) : strain ν (plane ν h) i j * ν j =
      (tangent ν h i + shearSq ν h * ν i) * (ν j*ν j) +
      ν i * (ν j*tangent ν h j) := by
    rw [plane_strain hn,tensor]
    ring
  rw [dot]
  simp only [e,sum_add_distrib,←mul_sum]
  rw [show (∑ j, ν j*ν j) = 1 from hn,
    show (∑ j, ν j * tangent ν h j) = 0 from tangent_dot hn h]
  ring

theorem offset_plane (ν : Vec) (δ : ℝ) : plane ν (offset ν δ) = squeeze ν δ := by
  funext i j
  rw [plane,offset,squeeze,tensor]
  ring

theorem offset_dot (hn : dot ν ν = 1) (δ : ℝ) : dot ν (offset ν δ) = -δ := by
  simp only [dot,offset,mul_left_comm (ν _) (-δ),←mul_sum]
  rw [show (∑ i, ν i * ν i) = 1 from hn,mul_one]

theorem offset_zero (hn : dot ν ν = 1) (δ : ℝ) :
    stretchN ν (offset ν δ) = 1-δ ∧ tangent ν (offset ν δ) = 0 ∧ shearSq ν (offset ν δ) = 0 := by
  have h : tangent ν (offset ν δ) = 0 := by
    funext i
    rw [tangent,offset_dot hn,offset,sub_self,Pi.zero_apply]
  refine ⟨?_,h,?_⟩
  · rw [stretchN,offset_dot hn,sub_eq_add_neg]
  simp [shearSq,h,dot]

end Kasumi.Impact.CrystalStability
#print axioms Kasumi.Impact.CrystalStability.plane_jac
#print axioms Kasumi.Impact.CrystalStability.plane_cofactor
#print axioms Kasumi.Impact.CrystalStability.plane_gram
#print axioms Kasumi.Impact.CrystalStability.tangent_dot
#print axioms Kasumi.Impact.CrystalStability.tangent_square
#print axioms Kasumi.Impact.CrystalStability.plane_strain
#print axioms Kasumi.Impact.CrystalStability.plane_strain_normal
#print axioms Kasumi.Impact.CrystalStability.offset_plane
#print axioms Kasumi.Impact.CrystalStability.offset_dot
#print axioms Kasumi.Impact.CrystalStability.offset_zero
