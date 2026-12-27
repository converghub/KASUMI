import BuriedWeakRotation

/-! The vorticity ratio is a second observation with a different conditioning constant. It compares two admissible profiles and does not presume an error bound on the raw velocity gradients. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

variable {q : ℝ} (h : Admits a p) (u : Admits a q)

include h u
theorem rotation_secant :
    rotationRatio q - rotationRatio p = 8*(q-p)/((q+3)*(p+3)) := by
  have hp := positive h
  have hq := positive u
  unfold rotationRatio
  field_simp
  ring

theorem rotation_distance :
    |q-p| = (q+3)*(p+3)/8 * |rotationRatio q - rotationRatio p| := by
  have hp := positive h
  have hq := positive u
  have hd : 0 < (q+3)*(p+3) := by positivity
  rw [rotation_secant h u,abs_div,abs_mul,abs_of_pos hd,
    abs_of_pos (show (0:ℝ)<8 by norm_num)]
  field_simp
  ring

theorem rotation_condition :
    |q-p| ≤ ((a.hi+3)^2/8)*|rotationRatio q - rotationRatio p| := by
  rw [rotation_distance h u,sq]
  have hp := positive h
  have hq := positive u
  have hl := h.2
  have hu := u.2
  have hs := hq.trans_le hu
  gcongr

theorem rotation_joint (L : I → ℝ) (i : I) :
    jointError L i (irreversible i q) (reversible L i q) p ≤
      (j i*(a.hi+3)^2/16)*|rotationRatio q - rotationRatio p| := by
  have he := half_pos (SlipShock.j_pos i)
  rw [jointError,exact_distance h u,
    show output L i q-output L i p = (j i/2)*(q-p) by unfold output; ring,
    abs_mul,abs_of_pos he]
  exact (mul_le_mul_of_nonneg_left (rotation_condition h u) he.le).trans_eq (by ring)

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.rotation_secant
#print axioms Kasumi.BuriedWeak.rotation_distance
#print axioms Kasumi.BuriedWeak.rotation_condition
#print axioms Kasumi.BuriedWeak.rotation_joint
