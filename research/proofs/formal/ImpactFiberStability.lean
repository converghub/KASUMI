import ImpactFiber
import ImpactCrystalRankOne

/-! The fibre law alone has a positive simple-shear mode but a negative
rank-one curvature at every sheared state. The destabilising line preserves
the Jacobian exactly, even for finite amplitudes. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled Finset PhaseAffine CrystalStability

def crossRate (F : Mat) (a b : Vec) (i j : Axis) :=
  pulled F a i * b j + pulled F a j * b i

theorem fiber_second (k : ℝ) (F : Mat) (a b : Vec) :
    HasDerivAt (deriv (fun t => store k (variation F a b t)))
      (k * ((crossRate F a b 1 2)^2 + 2 * gram F F 1 2 * (dot a a * b 1 * b 2))) 0 := by
  let r := crossRate F a b 1 2
  let q := dot a a * b 1 * b 2
  let g := gram F F 1 2
  have h (t : ℝ) : HasDerivAt (fun y => g + y*r + y^2*q) (r + 2*t*q) t := by
    have ht := hasDerivAt_id' t
    apply (((ht.mul_const r).const_add g).add ((ht.pow 2).mul_const q)).congr_deriv
    ring
  have hd : deriv (fun t => store k (variation F a b t)) =
      fun t => k * (g + t*r + t^2*q) * (r + 2*t*q) := by
    funext t
    simp only [store,expanded_gram]
    apply HasDerivAt.deriv
    apply (((h t).pow 2).const_mul (k/2)).congr_deriv
    ring
  rw [hd]
  apply (((h 0).const_mul k).mul
    ((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const q).const_add r)).congr_deriv
  unfold g r q
  ring

def bendAxis : Vec := ![1,0,0]
def bendNormal (G : ℝ) : Vec := ![0,1,-G]

theorem bend_volume (J G t : ℝ) :
    jac (variation (tilt J G) bendAxis (bendNormal G) t) = J := by
  simp [jac,Matrix.det_fin_three,variation,outer,tilt,bendAxis,bendNormal]

theorem bend_curvature (U : ℝ → ℝ) (k J G : ℝ) :
    HasDerivAt (deriv (fun t =>
      let F := variation (tilt J G) bendAxis (bendNormal G) t
      store k F + U (jac F))) (-2*k*G^2) 0 := by
  simp only [bend_volume,deriv_add_const']
  apply (fiber_second k (tilt J G) bendAxis (bendNormal G)).congr_deriv
  rw [tilt_gram]
  simp [crossRate,pulled,tilt,bendAxis,bendNormal,dot,Fin.sum_univ_three]
  ring

theorem negative_mode (U : ℝ → ℝ) {k G : ℝ} (hk : 0 < k) (hG : G ≠ 0) (J : ℝ) :
    ∃ a b : Vec, a ≠ 0 ∧ b ≠ 0 ∧ (∀ t, jac (variation (tilt J G) a b t) = J) ∧
      deriv (deriv (fun t =>
        let F := variation (tilt J G) a b t
        store k F + U (jac F))) 0 < 0 := by
  refine ⟨bendAxis,bendNormal G,?_,?_,bend_volume J G,?_⟩
  · intro h
    simpa [bendAxis] using congrFun h 0
  · intro h
    simpa [bendNormal] using congrFun h 1
  rw [(bend_curvature U k J G).deriv]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hk) (sq_pos_of_ne_zero hG)

theorem shear_mode (U : ℝ → ℝ) (k J G : ℝ) :
    HasDerivAt (deriv (fun t =>
      let F := variation (tilt J G) ![0,0,1] ![0,1,0] t
      store k F + U (jac F))) k 0 := by
  have h (t : ℝ) : jac (variation (tilt J G) ![0,0,1] ![0,1,0] t) = J := by
    simp [jac,Matrix.det_fin_three,variation,outer,tilt]
  simp only [h,deriv_add_const']
  apply (fiber_second k (tilt J G) ![0,0,1] ![0,1,0]).congr_deriv
  simp [crossRate,pulled,tilt,Fin.sum_univ_three]

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.fiber_second
#print axioms Kasumi.Impact.Atlas.Rail.bend_volume
#print axioms Kasumi.Impact.Atlas.Rail.bend_curvature
#print axioms Kasumi.Impact.Atlas.Rail.negative_mode
#print axioms Kasumi.Impact.Atlas.Rail.shear_mode
