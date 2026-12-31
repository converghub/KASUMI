import ImpactInterfaceMaterial

/-! Pure longitudinal waves along any chosen material axis. The rank-one
formula keeps the two orthogonal directions fixed. The normal component
of the Piola traction follows from the cofactor identity. -/
noncomputable section
namespace Kasumi.Impact.Interface
open Coupled Finset PhaseAffine

def squeeze (ν : Vec) (d : ℝ) : Mat := fun i j => eye i j - d * tensor ν i j

def impedance (A : Crystal) (d : ℝ) := Real.sqrt (A.K + A.B * d^2)

theorem impedance_pos (A : Crystal) (d : ℝ) : 0 < impedance A d :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg A.bulk (mul_nonneg A.stiffening.le (sq_nonneg _)))

theorem impedance_sq (A : Crystal) (d : ℝ) : impedance A d ^ 2 = A.K + A.B * d^2 :=
  Real.sq_sqrt (add_nonneg A.bulk.le (mul_nonneg A.stiffening.le (sq_nonneg _)))

variable {ν : Vec} {d : ℝ}

theorem squeeze_jac (hn : dot ν ν = 1) (d : ℝ) : jac (squeeze ν d) = 1-d := by
  simp +decide [squeeze,tensor,eye,jac,Matrix.det_fin_three]
  simp only [dot,Fin.sum_univ_three] at hn
  linear_combination -d * hn

theorem squeeze_normal (hn : dot ν ν = 1) (d : ℝ) (i : Axis) :
    (∑ j, squeeze ν d j i * ν j) = (1-d) * ν i := by
  have h (j : Axis) : squeeze ν d j i * ν j = eye j i * ν j - d * ν i * (ν j * ν j) := by
    rw [squeeze,tensor]
    ring
  simp only [h,sum_sub_distrib,←mul_sum]
  rw [show (∑ j, ν j * ν j) = 1 from hn]
  simp [eye,ite_mul]
  ring

theorem squeeze_strain (hn : dot ν ν = 1) (d : ℝ) : strain ν (squeeze ν d) = 0 := by
  funext i j
  have h (k : Axis) :
      squeeze ν d k i * squeeze ν d k j =
        eye k i * eye k j - d * ν j * (eye k i * ν k) -
        d * ν i * (eye k j * ν k) + d^2 * ν i * ν j * (ν k * ν k) := by
    simp only [squeeze,tensor]
    ring
  rw [strain,green,gram,squeeze_jac hn]
  simp only [h,sum_add_distrib,sum_sub_distrib,←mul_sum]
  rw [show (∑ j, ν j * ν j) = 1 from hn]
  simp [eye,ite_mul,tensor,eq_comm (a:=j)]
  ring

theorem squeeze_cofactor (hn : dot ν ν = 1) (hd : d < 1) (i : Axis) :
    dot (Solid.cofactor (squeeze ν d) i) ν = ν i := by
  let F := squeeze ν d
  have h : (∑ j, elastic (Solid.cofactor F) F i j * ν j) = (1-d) * ν i := by
    simp only [Solid.cofactor_power,show jac F = 1-d from squeeze_jac hn d]
    simp [eye,mul_ite,ite_mul]
  have ht : (∑ j, elastic (Solid.cofactor F) F i j * ν j) =
      (1-d) * dot (Solid.cofactor F i) ν := by
    simp only [elastic,sum_mul]
    rw [sum_comm]
    simp only [mul_assoc,←mul_sum,show ∀ k, (∑ j, F j k * ν j) = (1-d)*ν k from
      squeeze_normal hn d,dot]
    simp only [mul_sum,mul_left_comm (Solid.cofactor F i _) (1-d)]
  exact mul_left_cancel₀ (sub_pos.mpr hd).ne' (ht.symm.trans h)

theorem squeeze_stored (A : Crystal) (hn : dot ν ν = 1) (d : ℝ) :
    stored A ν (squeeze ν d) = A.K/2 * d^2 + A.B/4 * d^4 := by
  simp only [stored,squeeze_strain hn,squeeze_jac hn,contract,Pi.zero_apply,zero_mul,
    sum_const_zero]
  ring

theorem squeeze_traction (A : Crystal) (hn : dot ν ν = 1) (hd : d < 1) (i : Axis) :
    dot (piola A ν (squeeze ν d) i) ν = -impedance A d ^ 2 * d * ν i := by
  have hp : piola A ν (squeeze ν d) i = fun j =>
      -impedance A d ^ 2 * d * Solid.cofactor (squeeze ν d) i j := by
    funext j
    simp only [piola,modulus,squeeze_strain hn,squeeze_jac hn,contract,stretch,impedance_sq,
      Pi.zero_apply,zero_mul,mul_zero,sum_const_zero]
    ring
  rw [hp]
  simp only [dot,mul_assoc,←mul_sum]
  rw [show (∑ j, Solid.cofactor (squeeze ν d) i j * ν j) = ν i from squeeze_cofactor hn hd i]

theorem squeeze_work (A : Crystal) (hn : dot ν ν = 1) (hd : d < 1) (δ : ℝ) :
    contract (piola A ν (squeeze ν d)) (squeeze ν δ - squeeze ν 0) =
      impedance A d ^ 2 * d * δ := by
  have h (i : Axis) : (∑ j, piola A ν (squeeze ν d) i j *
      (squeeze ν δ - squeeze ν 0) i j) =
      -δ * ν i * dot (piola A ν (squeeze ν d) i) ν := by
    rw [dot,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [Pi.sub_apply,squeeze,tensor]
    ring
  have ht (i : Axis) : -δ * ν i * dot (piola A ν (squeeze ν d) i) ν =
      impedance A d ^ 2 * d * δ * (ν i * ν i) := by
    rw [squeeze_traction A hn hd]
    ring
  simp only [contract,h,ht,←mul_sum]
  rw [show (∑ i, ν i * ν i) = 1 from hn,mul_one]

end Kasumi.Impact.Interface
#print axioms Kasumi.Impact.Interface.impedance_pos
#print axioms Kasumi.Impact.Interface.impedance_sq
#print axioms Kasumi.Impact.Interface.squeeze_jac
#print axioms Kasumi.Impact.Interface.squeeze_normal
#print axioms Kasumi.Impact.Interface.squeeze_strain
#print axioms Kasumi.Impact.Interface.squeeze_cofactor
#print axioms Kasumi.Impact.Interface.squeeze_stored
#print axioms Kasumi.Impact.Interface.squeeze_traction
#print axioms Kasumi.Impact.Interface.squeeze_work
