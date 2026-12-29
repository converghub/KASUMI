import ImpactSolidLaw

/-! Energy of an orthogonal pair of material fibres. Only their deformed
inner product enters this specific energy. Axial compression can change
the density without changing the specific elastic stress at fixed shear. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled Finset

def tilt (J G : ℝ) : Mat := ![![J,0,0],![0,1,0],![0,G,1]]

def store (k : ℝ) (F : Mat) := k/2 * (gram F F 1 2)^2

def piola (k : ℝ) (F : Mat) : Mat := fun i =>
  ![0,k * gram F F 1 2 * F i 2,k * gram F F 1 2 * F i 1]

theorem piola_power (k : ℝ) (F H : Mat) :
    contract (piola k F) H =
      k * gram F F 1 2 * (gram H F 1 2 + gram F H 1 2) := by
  unfold contract
  conv_rhs =>
    arg 2
    unfold gram
    rw [←sum_add_distrib]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [piola,Fin.sum_univ_three]
  ring

theorem potential (k : ℝ) : Potential (store k) (piola k) := by
  intro F t H hF
  have hg : HasDerivAt (fun s => gram (F s) (F s) 1 2)
      (gram H (F t) 1 2 + gram (F t) H 1 2) t := by
    simpa only [gram,sum_add_distrib] using
      HasDerivAt.sum (u:=univ) (fun i _ => (hF i 1).mul (hF i 2))
  rw [piola_power]
  apply ((hg.pow 2).const_mul (k/2)).congr_deriv
  ring

theorem nonneg {k : ℝ} (hk : 0 ≤ k) (F : Mat) : 0 ≤ store k F :=
  mul_nonneg (by positivity) (sq_nonneg _)

theorem objective (k : ℝ) (Q F : Mat) (hQ : gram Q Q = eye) :
    store k (stretch Q F) = store k F := by
  rw [store,gram_frame Q F hQ,store]

theorem piola_frame (k : ℝ) (Q F : Mat) (hQ : gram Q Q = eye) :
    piola k (stretch Q F) = stretch Q (piola k F) := by
  funext i j
  simp only [piola,gram_frame Q F hQ]
  fin_cases j <;> simp [stretch,piola,mul_sum,mul_left_comm (Q i _)]

theorem stress_formula (k : ℝ) (F : Mat) (i j : Axis) :
    elastic (piola k F) F i j =
      k * gram F F 1 2 * (F i 2 * F j 1 + F i 1 * F j 2) := by
  simp [elastic,piola,Fin.sum_univ_three]
  ring

theorem symmetric (k : ℝ) (F : Mat) (i j : Axis) :
    elastic (piola k F) F i j = elastic (piola k F) F j i := by
  rw [stress_formula,stress_formula]
  ring

theorem tilt_jac (J G : ℝ) : jac (tilt J G) = J := by
  simp [jac,Matrix.det_fin_three,tilt]

theorem tilt_gram (J G : ℝ) : gram (tilt J G) (tilt J G) 1 2 = G := by
  simp [gram,tilt,Fin.sum_univ_three]

theorem tilt_store (k J G : ℝ) : store k (tilt J G) = k/2 * G^2 := by
  rw [store,tilt_gram]

theorem tilt_positive {k G : ℝ} (hk : 0 < k) (hG : G ≠ 0) (J : ℝ) :
    0 < store k (tilt J G) := by
  rw [tilt_store]
  exact mul_pos (half_pos hk) (sq_pos_of_ne_zero hG)

theorem tilt_stress (k J G : ℝ) :
    elastic (piola k (tilt J G)) (tilt J G) = ![![0,0,0],![0,0,k*G],![0,k*G,2*k*G^2]] := by
  funext i j
  rw [stress_formula,tilt_gram]
  fin_cases i <;> fin_cases j <;> simp [tilt]
  ring

theorem piola_axial (k J G : ℝ) (i : Axis) : piola k (tilt J G) i 0 = 0 := rfl

theorem compression (k G : ℝ) {J L : ℝ} (h : J < L) :
    jac (tilt J G) < jac (tilt L G) ∧
    store k (tilt J G) = store k (tilt L G) ∧
    elastic (piola k (tilt J G)) (tilt J G) = elastic (piola k (tilt L G)) (tilt L G) := by
  simp only [tilt_jac,tilt_store,tilt_stress,h,and_self]

theorem store_zero : store 0 = 0 := by
  funext F
  simp [store]

theorem piola_zero : piola 0 = 0 := by
  funext F i j
  fin_cases j <;> simp [piola]

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.piola_power
#print axioms Kasumi.Impact.Atlas.Rail.potential
#print axioms Kasumi.Impact.Atlas.Rail.nonneg
#print axioms Kasumi.Impact.Atlas.Rail.objective
#print axioms Kasumi.Impact.Atlas.Rail.piola_frame
#print axioms Kasumi.Impact.Atlas.Rail.stress_formula
#print axioms Kasumi.Impact.Atlas.Rail.symmetric
#print axioms Kasumi.Impact.Atlas.Rail.tilt_jac
#print axioms Kasumi.Impact.Atlas.Rail.tilt_gram
#print axioms Kasumi.Impact.Atlas.Rail.tilt_store
#print axioms Kasumi.Impact.Atlas.Rail.tilt_positive
#print axioms Kasumi.Impact.Atlas.Rail.tilt_stress
#print axioms Kasumi.Impact.Atlas.Rail.piola_axial
#print axioms Kasumi.Impact.Atlas.Rail.compression
#print axioms Kasumi.Impact.Atlas.Rail.store_zero
#print axioms Kasumi.Impact.Atlas.Rail.piola_zero
