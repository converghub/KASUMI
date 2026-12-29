import ImpactFiber

/-! An objective reinforcement that is invisible on all tilted states.
The mismatch compares the right Cauchy-Green tensor with the tensor of
the tilt having the same determinant and transverse inner product.
Both the energy correction and its entire first variation vanish there. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled Finset

def target (J G : ℝ) : Mat := ![![J^2,0,0],![0,1+G^2,G],![0,G,1]]

def targetRate (J G L H : ℝ) : Mat :=
  ![![2*J*L,0,0],![0,2*G*H,H],![0,H,0]]

def mismatch (F : Mat) : Mat := gram F F - target (jac F) (gram F F 1 2)

def reinforced (k : ℝ) (F : Mat) :=
  store k F + k/2 * contract (mismatch F) (mismatch F)

def reinforcedPiola (k : ℝ) (F : Mat) : Mat := fun i j =>
  piola k F i j + 2*k * (stretch F (mismatch F) i j -
    jac F * mismatch F 0 0 * Solid.cofactor F i j -
    mismatch F 1 1 * piola 1 F i j)

theorem tilt_mismatch (J G : ℝ) : mismatch (tilt J G) = 0 := by
  rw [mismatch,tilt_jac,tilt_gram]
  funext i j
  fin_cases i <;> fin_cases j <;> simp [gram,tilt,target,Fin.sum_univ_three] <;> ring

theorem reinforced_tilt (k J G : ℝ) : reinforced k (tilt J G) = store k (tilt J G) := by
  simp [reinforced,tilt_mismatch,contract]

theorem reinforced_piola_tilt (k J G : ℝ) :
    reinforcedPiola k (tilt J G) = piola k (tilt J G) := by
  funext i j
  simp [reinforcedPiola,tilt_mismatch,stretch]

theorem reinforced_objective (k : ℝ) (Q F : Mat) (hQ : gram Q Q = eye) (hJ : jac Q = 1) :
    reinforced k (stretch Q F) = reinforced k F := by
  have hj : jac (stretch Q F) = jac F := by
    change (Matrix.of Q * Matrix.of F).det = jac F
    rw [Matrix.det_mul,show (Matrix.of Q).det = 1 from hJ,one_mul]
    rfl
  simp only [reinforced,objective k Q F hQ,mismatch,hj,gram_frame Q F hQ]

theorem reinforced_nonneg {k : ℝ} (hk : 0 ≤ k) (F : Mat) : 0 ≤ reinforced k F :=
  add_nonneg (nonneg hk _) (mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _))

theorem mismatch_symm (F : Mat) (i j : Axis) : mismatch F i j = mismatch F j i := by
  have ht (J G : ℝ) : target J G i j = target J G j i := by
    fin_cases i <;> fin_cases j <;> rfl
  simp only [mismatch,Pi.sub_apply,ht,gram,mul_comm (F _ i)]

theorem target_derivative {J G : ℝ → ℝ} {L H t : ℝ} (hJ : HasDerivAt J L t)
    (hG : HasDerivAt G H t) (i j : Axis) :
    HasDerivAt (fun s => target (J s) (G s) i j) (targetRate (J t) (G t) L H i j) t := by
  fin_cases i <;> fin_cases j
  · apply (hJ.pow 2).congr_deriv
    change _ = 2 * J t * L
    ring
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · apply ((hG.pow 2).const_add 1).congr_deriv
    change _ = 2 * G t * H
    ring
  · exact hG
  · exact hasDerivAt_const _ _
  · exact hG
  · exact hasDerivAt_const _ _

theorem target_work (F : Mat) (L H : ℝ) :
    contract (mismatch F) (targetRate (jac F) (gram F F 1 2) L H) =
      2 * (jac F * mismatch F 0 0 * L + mismatch F 1 1 * (gram F F 1 2 * H)) := by
  have h : mismatch F 1 2 = 0 := by simp [mismatch,target]
  simp [contract,targetRate,Fin.sum_univ_three,mismatch_symm F 2 1,h]
  ring

theorem mismatch_work (F B : Mat) :
    contract (mismatch F) (gram B F + gram F B) =
      2 * contract (stretch F (mismatch F)) B := by
  have h : contract (mismatch F) (gram B F) = contract (mismatch F) (gram F B) := by
    unfold contract gram
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [mismatch_symm F j i]
    simp only [mul_comm (B _ j)]
  rw [show ∀ S A C : Mat, contract S (A + C) = contract S A + contract S C from
    fun _ _ _ => by simp [contract,mul_add,sum_add_distrib],h,gram_contraction,two_mul]

theorem reinforced_potential (k : ℝ) : Potential (reinforced k) (reinforcedPiola k) := by
  intro F t B hF
  let D := gram B (F t) + gram (F t) B
  let L := contract (Solid.cofactor (F t)) B
  let R := D - targetRate (jac (F t)) (gram (F t) (F t) 1 2) L (D 1 2)
  have hg (i j : Axis) : HasDerivAt (fun s => gram (F s) (F s) i j) (D i j) t := by
    simpa only [D,Pi.add_apply,gram,sum_add_distrib] using
      HasDerivAt.sum (u:=univ) (fun m _ => (hF m i).mul (hF m j))
  have hd (i j : Axis) : HasDerivAt (fun s => mismatch (F s) i j * mismatch (F s) i j)
      (2 * (mismatch (F t) i j * R i j)) t := by
    have hm : HasDerivAt (fun s => mismatch (F s) i j) (R i j) t :=
      (hg i j).sub (target_derivative (Solid.cofactor_rate F t B hF) (hg 1 2) i j)
    apply (hm.mul hm).congr_deriv
    ring
  have hs := (HasDerivAt.sum (u:=univ) fun i _ =>
    HasDerivAt.sum (u:=univ) fun j _ => hd i j).const_mul (k/2)
  have hp : contract (reinforcedPiola k (F t)) B = contract (piola k (F t)) B +
      2*k * (contract (stretch (F t) (mismatch (F t))) B -
        jac (F t) * mismatch (F t) 0 0 * L -
        mismatch (F t) 1 1 * contract (piola 1 (F t)) B) := by
    simp only [L,reinforcedPiola,contract,add_mul,sub_mul,mul_sub,sum_add_distrib,
      sum_sub_distrib,mul_sum,mul_assoc]
  rw [hp,piola_power 1]
  apply ((potential k F t B hF).add hs).congr_deriv
  simp only [←mul_sum]
  change _ + _ * (2 * contract (mismatch (F t)) R) = _
  unfold R D
  rw [show ∀ S A C : Mat, contract S (A - C) = contract S A - contract S C from
    fun _ _ _ => by simp [contract,mul_sub,sum_sub_distrib],mismatch_work,target_work]
  simp only [Pi.add_apply]
  ring

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.tilt_mismatch
#print axioms Kasumi.Impact.Atlas.Rail.reinforced_tilt
#print axioms Kasumi.Impact.Atlas.Rail.reinforced_piola_tilt
#print axioms Kasumi.Impact.Atlas.Rail.reinforced_objective
#print axioms Kasumi.Impact.Atlas.Rail.reinforced_nonneg
#print axioms Kasumi.Impact.Atlas.Rail.mismatch_symm
#print axioms Kasumi.Impact.Atlas.Rail.target_derivative
#print axioms Kasumi.Impact.Atlas.Rail.target_work
#print axioms Kasumi.Impact.Atlas.Rail.mismatch_work
#print axioms Kasumi.Impact.Atlas.Rail.reinforced_potential
