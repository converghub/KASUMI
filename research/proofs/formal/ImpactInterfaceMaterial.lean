import ImpactSolidLaw

/-! A transversely isotropic hyperelastic family with quartic volumetric
stiffening. The full tensor strain vanishes precisely when the Green strain
agrees with the pure longitudinal distortion at the same Jacobian. -/
noncomputable section
namespace Kasumi.Impact.Interface
open Coupled Finset PhaseAffine

structure Crystal where
  K : ℝ
  B : ℝ
  μ : ℝ
  p : ℝ
  T : ℝ
  bulk : 0 < K
  stiffening : 0 < B
  shear : 0 < μ
  compression : 0 < p
  warm : 0 < T

def tensor (ν : Vec) : Mat := fun i j => ν i * ν j

def strain (ν : Vec) (F : Mat) : Mat := fun i j =>
  green F i j - (jac F ^ 2 - 1) * tensor ν i j

def stored (A : Crystal) (ν : Vec) (F : Mat) :=
  A.K / 2 * (jac F - 1)^2 + A.B / 4 * (jac F - 1)^4 +
    A.μ / 4 * contract (strain ν F) (strain ν F)

def modulus (A : Crystal) (ν : Vec) (F : Mat) :=
  A.K * (jac F - 1) + A.B * (jac F - 1)^3 -
    A.μ * jac F * contract (strain ν F) (tensor ν)

def piola (A : Crystal) (ν : Vec) (F : Mat) : Mat := fun i j =>
  modulus A ν F * Solid.cofactor F i j + A.μ * stretch F (strain ν F) i j

theorem strain_symm (ν : Vec) (F : Mat) (i j : Axis) :
    strain ν F i j = strain ν F j i := by
  rw [strain,strain,green_symm F i j,tensor,tensor,mul_comm (ν i)]

theorem strain_rate (ν : Vec) (F H : Mat) :
    contract (strain ν F) (fun i j => gram H F i j + gram F H i j -
      2 * jac F * contract (Solid.cofactor F) H * tensor ν i j) =
      2 * contract (stretch F (strain ν F)) H -
      2 * jac F * contract (Solid.cofactor F) H * contract (strain ν F) (tensor ν) := by
  have h : contract (strain ν F) (gram H F) = contract (strain ν F) (gram F H) := by
    unfold contract gram
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [strain_symm ν F j i]
    simp only [mul_comm (H _ j)]
  have step (r : ℝ) :
      contract (strain ν F) (fun i j => gram H F i j + gram F H i j - r * tensor ν i j) =
        contract (strain ν F) (gram H F) + contract (strain ν F) (gram F H) -
        r * contract (strain ν F) (tensor ν) := by
    simp only [contract,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,mul_sum,
      mul_left_comm (strain ν F _ _) r]
  rw [step,h,gram_contraction,two_mul (contract _ _)]

theorem crystal_potential (A : Crystal) (ν : Vec) : Potential (stored A ν) (piola A ν) := by
  intro F t H hF
  let J := contract (Solid.cofactor (F t)) H
  let S : Mat := fun i j => gram H (F t) i j + gram (F t) H i j -
    2 * jac (F t) * J * tensor ν i j
  have hj := Solid.cofactor_rate F t H hF
  have hs (i j : Axis) : HasDerivAt (fun s => strain ν (F s) i j) (S i j) t := by
    have hg := (HasDerivAt.sum (u:=univ) fun k _ => (hF k i).mul (hF k j)).sub_const (eye i j)
    have hq := (((hj.pow 2).sub_const 1).mul_const (tensor ν i j))
    simpa only [strain,green,gram,S,J,sum_add_distrib,Nat.cast_ofNat,Nat.reduceSub,pow_one]
      using hg.sub hq
  have hσ (i j : Axis) : HasDerivAt (fun s => strain ν (F s) i j * strain ν (F s) i j)
      (2 * (strain ν (F t) i j * S i j)) t := by
    convert (hs i j).mul (hs i j) using 1
    ring
  have hd := (HasDerivAt.sum (u:=univ) fun i _ =>
    HasDerivAt.sum (u:=univ) fun j _ => hσ i j).const_mul (A.μ/4)
  have hk := (((hj.sub_const 1).pow 2).const_mul (A.K/2))
  have hb := (((hj.sub_const 1).pow 4).const_mul (A.B/4))
  have hp : contract (piola A ν (F t)) H = modulus A ν (F t) * J +
      A.μ * contract (stretch (F t) (strain ν (F t))) H := by
    simp only [J,contract,piola,add_mul,sum_add_distrib,mul_sum,mul_assoc]
  rw [hp]
  convert (hk.add hb).add hd using 1
  simp only [←mul_sum]
  change _ = _ + _ * (2 * contract (strain ν (F t)) S)
  unfold S J
  rw [strain_rate,modulus]
  ring

theorem crystal_objective (A : Crystal) (ν : Vec) (Q F : Mat)
    (hQ : gram Q Q = eye) (hJ : jac Q = 1) :
    stored A ν (stretch Q F) = stored A ν F := by
  have hj : jac (stretch Q F) = jac F := by
    change (Matrix.of Q * Matrix.of F).det = jac F
    rw [Matrix.det_mul,show (Matrix.of Q).det = 1 from hJ,one_mul]
    rfl
  have hs : strain ν (stretch Q F) = strain ν F := by
    funext i j
    simp only [strain,hj,green,gram_frame Q F hQ]
  rw [stored,hs,hj,stored]

theorem crystal_nonneg (A : Crystal) (ν : Vec) (F : Mat) : 0 ≤ stored A ν F := by
  have hk := A.bulk
  have hb := A.stiffening
  have hm := A.shear
  have h : 0 ≤ contract (strain ν F) (strain ν F) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _
  unfold stored
  positivity

theorem crystal_symm (A : Crystal) (ν : Vec) (F : Mat) (i j : Axis) :
    elastic (piola A ν F) F i j = elastic (piola A ν F) F j i := by
  have hp (i j : Axis) : elastic (piola A ν F) F i j =
      modulus A ν F * (jac F * eye i j) + A.μ * elastic (stretch F (strain ν F)) F i j := by
    rw [←Solid.cofactor_power]
    simp only [elastic,piola,add_mul,sum_add_distrib,mul_sum,mul_assoc]
  rw [hp,hp,show eye i j = eye j i by simp [eye,eq_comm]]
  congr 2
  simp only [elastic,stretch,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [strain_symm ν F k l]
  ring

end Kasumi.Impact.Interface
#print axioms Kasumi.Impact.Interface.strain_symm
#print axioms Kasumi.Impact.Interface.strain_rate
#print axioms Kasumi.Impact.Interface.crystal_potential
#print axioms Kasumi.Impact.Interface.crystal_objective
#print axioms Kasumi.Impact.Interface.crystal_nonneg
#print axioms Kasumi.Impact.Interface.crystal_symm
