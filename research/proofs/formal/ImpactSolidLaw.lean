import ImpactLayer

/-! An objective finite-strain solid with a preferred material axis. Volume
change controls longitudinal loading. The remaining Green components resist
shear and transverse stretch. All energies are per unit reference mass. -/
noncomputable section
namespace Kasumi.Impact.Solid
open Coupled Finset

structure Material where
  ρ : ℝ
  c : ℝ
  p : ℝ
  e : ℝ
  density : 0 < ρ
  speed : 0 < c
  base : 0 ≤ p
  warm : 0 < e

def impedance (a : Material) := a.ρ * a.c
def stretchRatio (a : Material) (v : ℝ) := 1 - v/a.c

/-- Twice the Green strain, omitting only the longitudinal entry. -/
def transverse (F : Mat) : Mat :=
  fun i j => if i = 0 ∧ j = 0 then 0 else green F i j

def cofactor (F : Mat) : Mat := fun i j => (Matrix.of F).adjugate j i

def energy (a : Material) (F : Mat) :=
  a.c^2/2 * (jac F - 1)^2 + a.c^2/4 * contract (transverse F) (transverse F)

def gradient (a : Material) (F : Mat) : Mat := fun i j =>
  a.c^2 * (jac F - 1) * cofactor F i j + a.c^2 * stretch F (transverse F) i j

theorem cofactor_rate : Potential jac cofactor := by
  intro F t B hF
  have term (i j k : Axis) := ((hF 0 i).mul (hF 1 j)).mul (hF 2 k)
  have d := (((((term 0 1 2).sub (term 0 2 1)).sub (term 1 0 2)).add (term 1 2 0)).add
    (term 2 0 1)).sub (term 2 1 0)
  simp only [jac,Matrix.det_fin_three,Matrix.of_apply]
  convert d using 1
  simp [contract,cofactor,Matrix.adjugate_fin_three,Fin.sum_univ_three]
  ring

theorem cofactor_power (F : Mat) (i j : Axis) :
    elastic (cofactor F) F i j = jac F * eye i j := by
  have h := congrArg (fun A : Matrix Axis Axis ℝ => A j i) (Matrix.mul_adjugate (Matrix.of F))
  simpa only [Matrix.mul_apply,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply,elastic,cofactor,jac,eye,eq_comm (a:=j),mul_comm (F j _)] using h

theorem transverse_symm (F : Mat) (i j : Axis) :
    transverse F i j = transverse F j i := by
  simp only [transverse,and_comm (a:=i = 0),green_symm F i j]

theorem transverse_rate (F B : Mat) :
    contract (transverse F) (fun i j => gram B F i j + gram F B i j) =
      2 * contract (stretch F (transverse F)) B := by
  have h : contract (transverse F) (gram B F) = contract (transverse F) (gram F B) := by
    unfold contract gram
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [transverse_symm F j i]
    simp only [mul_comm (B _ j)]
  rw [show ∀ S A C : Mat, contract S (fun i j => A i j + C i j) =
    contract S A + contract S C from fun _ _ _ => by simp [contract,mul_add,sum_add_distrib],
    h,gram_contraction,two_mul]

theorem potential (a : Material) : Potential (energy a) (gradient a) := by
  intro F t B hF
  let H : Mat := fun i j => gram B (F t) i j + gram (F t) B i j
  have hd (i j) : HasDerivAt (fun s => transverse (F s) i j * transverse (F s) i j)
      (2 * (transverse (F t) i j * H i j)) t := by
    by_cases ij : i = 0 ∧ j = 0
    · simp only [transverse,ij,and_self,if_true,zero_mul,mul_zero]
      exact hasDerivAt_const t (0 : ℝ)
    have hg : HasDerivAt (fun s => green (F s) i j) (H i j) t := by
      have h := HasDerivAt.sum (u:=univ) fun k _ => (hF k i).mul (hF k j)
      simpa only [green,gram,H,sum_add_distrib] using h.sub_const (eye i j)
    simp only [transverse,ij,if_false]
    convert hg.mul hg using 1
    ring
  have ht := (HasDerivAt.sum (u:=univ) fun i _ =>
    HasDerivAt.sum (u:=univ) fun j _ => hd i j).const_mul (a.c^2/4)
  have hj := (((cofactor_rate F t B hF).sub_const 1).pow 2).const_mul (a.c^2/2)
  have eq : contract (gradient a (F t)) B = a.c^2 * (jac (F t) - 1) * contract (cofactor (F t)) B +
      a.c^2 * contract (stretch (F t) (transverse (F t))) B := by
    simp only [contract,gradient,add_mul,sum_add_distrib,mul_sum,mul_assoc]
  rw [eq]
  convert hj.add ht using 1
  simp only [←mul_sum]
  change _ = _ + _ * (2 * contract (transverse (F t)) H)
  unfold H
  rw [transverse_rate]
  ring

theorem nonneg (a : Material) (F : Mat) : 0 ≤ energy a F :=
  add_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _))

theorem objective (a : Material) (Q F : Mat) (hQ : gram Q Q = eye) (hJ : jac Q = 1) :
    energy a (stretch Q F) = energy a F := by
  have j : jac (stretch Q F) = jac F := by
    change (Matrix.of Q * Matrix.of F).det = jac F
    rw [Matrix.det_mul,show (Matrix.of Q).det = 1 from hJ,one_mul]
    rfl
  have g : transverse (stretch Q F) = transverse F := by
    funext i k
    simp only [transverse,green,gram_frame Q F hQ]
  rw [energy,j,g,energy]

theorem elastic_formula (a : Material) (F : Mat) (i j : Axis) :
    elastic (gradient a F) F i j = a.c^2 * (jac F - 1) * (jac F * eye i j) +
      a.c^2 * elastic (stretch F (transverse F)) F i j := by
  rw [←cofactor_power]
  simp only [elastic,gradient,add_mul,sum_add_distrib,mul_sum,mul_assoc]

theorem symmetric (a : Material) (F : Mat) (i j : Axis) :
    elastic (gradient a F) F i j = elastic (gradient a F) F j i := by
  rw [elastic_formula,elastic_formula,show eye i j = eye j i by simp [eye,eq_comm]]
  congr 2
  simp only [elastic,stretch,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [transverse_symm F k l]
  ring

theorem shear_energy (a : Material) (t : ℝ) :
    energy a (shearMap t) = a.c^2/4 * (2*t^2 + t^4) := by
  have eq : transverse (shearMap t) = green (shearMap t) := by
    funext i j
    by_cases h : i = 0 ∧ j = 0
    · rcases h with ⟨rfl,rfl⟩
      simp +decide [transverse,green,gram,shearMap,eye,shearGrad,Fin.sum_univ_three]
    · simp only [transverse,h,if_false]
  rw [energy,eq,shear_volume,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]
  exact Coupled.shear_energy _ _

theorem restoring (a : Material) (t : ℝ) :
    contract (elastic (gradient a (shearMap t)) (shearMap t)) shearGrad = a.c^2 * (t+t^3) := by
  apply (stored_rate (potential a) (shear_path t)).unique
  simp_rw [shear_energy]
  convert ((((hasDerivAt_id' t).pow 2).const_mul 2).add ((hasDerivAt_id' t).pow 4)).const_mul
    (a.c^2/4) using 1
  ring

end Kasumi.Impact.Solid
#print axioms Kasumi.Impact.Solid.cofactor_rate
#print axioms Kasumi.Impact.Solid.cofactor_power
#print axioms Kasumi.Impact.Solid.transverse_symm
#print axioms Kasumi.Impact.Solid.transverse_rate
#print axioms Kasumi.Impact.Solid.potential
#print axioms Kasumi.Impact.Solid.nonneg
#print axioms Kasumi.Impact.Solid.objective
#print axioms Kasumi.Impact.Solid.elastic_formula
#print axioms Kasumi.Impact.Solid.symmetric
#print axioms Kasumi.Impact.Solid.shear_energy
#print axioms Kasumi.Impact.Solid.restoring
