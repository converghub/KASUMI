import EvolveSolid

/-! An objective elastic potential measured per reference volume.
A spherical stretch produces no shear stress. The volumetric response is
carried by a distinct function of the Jacobian in the fluid-solid model. -/
noncomputable section
namespace Kasumi.FreeBoundary
open Coupled hiding elastic
open Finset

def deviator (C : Mat) : Mat := fun i j => C i j - trace C / 3 * eye i j

def shearStrain (F : Mat) : Mat := deviator (gram F F)

def elastic (F : Mat) : ℝ := contract (shearStrain F) (shearStrain F) / 2

def piola (F : Mat) : Mat := fun i j => 2 * stretch F (shearStrain F) i j

def shearStress (F : Mat) : Mat := Coupled.elastic (piola F) F

def work (F A : Mat) : ℝ := contract (shearStress F) A

theorem elastic_nonneg (F : Mat) : 0 ≤ elastic F :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _) (by norm_num)

theorem shear_symm (F : Mat) (i j : Axis) : shearStrain F i j = shearStrain F j i := by
  simp only [shearStrain,deviator,eye,eq_comm (a := i),gram,mul_comm (F _ i)]

theorem deviator_trace (C : Mat) : trace (deviator C) = 0 := by
  simp [deviator,trace,eye,Fin.sum_univ_three]
  ring

theorem shear_deviator (F C : Mat) :
    contract (shearStrain F) (deviator C) = contract (shearStrain F) C := by
  have he : trace (shearStrain F) = 0 := deviator_trace _
  have e : contract (shearStrain F) (deviator C) =
      contract (shearStrain F) C - trace (shearStrain F) * (trace C / 3) := by
    simp [contract,deviator,mul_sub,sum_sub_distrib,trace,eye,ite_zero_mul,← mul_assoc,
      sum_mul,mul_ite]
  rw [e, he, zero_mul, sub_zero]

theorem shear_rate (F B : Mat) :
    contract (shearStrain F) (deviator (fun i j => gram B F i j + gram F B i j)) =
      contract (piola F) B := by
  rw [shear_deviator]
  have h : contract (shearStrain F) (gram B F) = contract (shearStrain F) (gram F B) := by
    unfold contract gram
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [shear_symm F j i]
    simp only [mul_comm (B _ j)]
  rw [show ∀ S A C : Mat, contract S (fun i j => A i j + C i j) =
    contract S A + contract S C from fun _ _ _ => by simp [contract,mul_add,sum_add_distrib]]
  rw [h, gram_contraction, ← two_mul]
  simp only [contract,piola,mul_sum,mul_assoc]

theorem elastic_potential : Potential elastic piola := by
  intro F t B hF
  let H : Mat := fun i j => gram B (F t) i j + gram (F t) B i j
  have hg (i j) : HasDerivAt (fun s => gram (F s) (F s) i j) (H i j) t := by
    simpa only [gram,H,sum_add_distrib] using
      HasDerivAt.sum (u := univ) fun k _ => (hF k i).mul (hF k j)
  have ht : HasDerivAt (fun s => trace (gram (F s) (F s))) (trace H) t :=
    HasDerivAt.sum (u := univ) fun k _ => hg k k
  have hs (i j) : HasDerivAt (fun s => shearStrain (F s) i j) (deviator H i j) t :=
    (hg i j).sub ((ht.div_const 3).mul_const (eye i j))
  have hd (i j) : HasDerivAt (fun s => shearStrain (F s) i j * shearStrain (F s) i j)
      (2 * (shearStrain (F t) i j * deviator H i j)) t := by
    convert (hs i j).mul (hs i j) using 1
    ring
  have hd' := (HasDerivAt.sum (u := univ) fun i _ =>
    HasDerivAt.sum (u := univ) fun j _ => hd i j).div_const 2
  refine hd'.congr_deriv ?_
  rw [← shear_rate]
  change _ = contract (shearStrain (F t)) (deviator H)
  simp only [← mul_sum, contract]
  ring

theorem elastic_rate {F : ℝ → Mat} {t : ℝ} {A : Mat}
    (hf : ∀ i j, HasDerivAt (fun s => F s i j) (stretch A (F t) i j) t) :
    HasDerivAt (fun s => elastic (F s)) (work (F t) A) t :=
  stored_rate elastic_potential hf

theorem motion_work {χ v : Evolve.Solid.Field} {t : ℝ} {a : Vec}
    (h : Evolve.Solid.MotionAt χ v t a) :
    HasDerivAt (fun s => elastic (Evolve.Solid.gradient χ s a))
      (work (Evolve.Solid.gradient χ t a) (Evolve.Solid.gradient v t (χ t a))) t :=
  Evolve.Solid.energy_rate h elastic_potential

theorem shear_scale (s : ℝ) : shearStrain (s • eye) = 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [shearStrain,deviator,trace,gram,eye,Fin.sum_univ_three]

theorem elastic_scale (s : ℝ) : elastic (s • eye) = 0 := by
  simp [elastic,shear_scale,contract]

theorem work_scale (s : ℝ) (A : Mat) : work (s • eye) A = 0 := by
  simp [work,contract,shearStress,Coupled.elastic,piola,stretch,shear_scale]

theorem work_eye (F : Mat) : work F eye = 4 * elastic F := by
  have hu : stretch eye F = F := by
    funext i j
    simp [stretch,eye,ite_mul]
  have he : contract (shearStrain F) (shearStrain F) = contract (stretch F (shearStrain F)) F :=
    (shear_deviator F (gram F F)).trans (gram_contraction _ _ _)
  unfold work shearStress elastic
  rw [← elastic_power,hu,he]
  have hh : contract (piola F) F = 2 * contract (stretch F (shearStrain F)) F := by
    simp only [piola,contract,mul_sum,mul_assoc]
  rw [hh]
  ring

theorem elastic_objective (R F : Mat) (hr : gram R R = eye) :
    elastic (stretch R F) = elastic F := by
  have left (A B C : Mat) : gram (stretch A B) C = gram B (gram A C) := by
    funext i j
    simp only [gram,stretch,mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have right (A B C : Mat) : gram A (stretch B C) = stretch (gram A B) C := by
    funext i j
    simp only [gram,stretch,mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hu : stretch eye F = F := by
    funext i j
    simp [stretch,eye,ite_mul]
  have he : gram (stretch R F) (stretch R F) = gram F F := by
    rw [left,right,hr,hu]
  simp only [elastic,shearStrain,he]

theorem stress_symm (F : Mat) (i j : Axis) : shearStress F i j = shearStress F j i := by
  simp only [shearStress,Coupled.elastic,piola,stretch,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [shear_symm F k l]
  ring

theorem work_skew (F A : Mat) (h : ∀ i j, A i j = -A j i) : work F A = 0 := by
  have he : work F A = -work F A := by
    simp only [work,contract,← sum_neg_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [stress_symm F j i,h j i,mul_neg]
  linarith

def simpleShear (s : ℝ) : Mat := ![![1,s,0],![0,1,0],![0,0,1]]

theorem shear_value (s : ℝ) : elastic (simpleShear s) = s^2 + s^4 / 3 := by
  simp [elastic,simpleShear,shearStrain,contract,deviator,gram,trace,eye,Fin.sum_univ_three]
  ring

theorem shear_cost {s : ℝ} (hs : s ≠ 0) :
    jac (simpleShear s) = 1 ∧ 0 < elastic (simpleShear s) := by
  refine ⟨by simp [jac,Matrix.det_fin_three,simpleShear],?_⟩
  rw [shear_value]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) (by positivity)

end Kasumi.FreeBoundary
end
#print axioms Kasumi.FreeBoundary.elastic_nonneg
#print axioms Kasumi.FreeBoundary.shear_symm
#print axioms Kasumi.FreeBoundary.deviator_trace
#print axioms Kasumi.FreeBoundary.shear_deviator
#print axioms Kasumi.FreeBoundary.shear_rate
#print axioms Kasumi.FreeBoundary.elastic_potential
#print axioms Kasumi.FreeBoundary.elastic_rate
#print axioms Kasumi.FreeBoundary.motion_work
#print axioms Kasumi.FreeBoundary.shear_scale
#print axioms Kasumi.FreeBoundary.elastic_scale
#print axioms Kasumi.FreeBoundary.work_scale
#print axioms Kasumi.FreeBoundary.work_eye
#print axioms Kasumi.FreeBoundary.elastic_objective
#print axioms Kasumi.FreeBoundary.stress_symm
#print axioms Kasumi.FreeBoundary.work_skew
#print axioms Kasumi.FreeBoundary.shear_value
#print axioms Kasumi.FreeBoundary.shear_cost
