import CaseForceSign

/-! To compare squared errors differing on a single face, locate the
ideal coordinate relative to the midpoint, without subtracting two
nearly equal global estimates. -/
noncomputable section
namespace Kasumi.CaseForce
open Kasumi.PressureWork Kasumi.WallLedger

variable {V E : Type*} [Fintype V] [Fintype E]

theorem same_target (g : Mesh V E) (u h k : Vec E) (p q b : Vec V)
    (hp : B g h = B g (u-J g p)-b) (hq : B g k = B g (u-J g q)-b) :
    target g (u-J g p) h = target g (u-J g q) k := by
  rcases le_total (sqN (R g) (u-target g (u-J g p) h))
    (sqN (R g) (u-target g (u-J g q) k)) with le|le
  · exact ((affine_unique g _ _ _ _ _ hq (target_load _ hp)).mp le).symm
  · exact (affine_unique g _ _ _ _ _ hp (target_load _ hq)).mp le

theorem coordinate_sq (c : Input V E) (hw : valid c) (i : E) :
    (exact c hw i - (pred c i:ℝ))^2 ≤ (c.w i:ℝ) * (gram c.h c.h:ℝ) := by
  let g := model c hw
  let y := Q g (vec c.h)
  have bound : sqN (R g) y ≤ (gram c.h c.h:ℝ) := by
    apply le_trans _ (integer_cap c hw c.h)
    rw [orthogonal g (vec c.h)]
    exact le_add_of_nonneg_left (sq_nonnegative _ (R_nn g))
  have part : R g i * (y i)^2 ≤ sqN (R g) y := by
    rw [sq_sum]
    exact Finset.single_le_sum (f := fun j => R g j * (y j)^2)
      (fun j _ => mul_nonneg (R_nn g j) (sq_nonneg _)) (Finset.mem_univ i)
  have e : exact c hw i = (pred c i:ℝ) - y i := rfl
  rw [e,sub_right_comm,sub_self,zero_sub,neg_sq]
  exact (inv_mul_le_iff₀ (g.pos i)).mp (part.trans bound)

theorem closer_single (w x y z : Vec E) (hw : ∀ i, 0 < w i)
    (i : E) (hrest : ∀ j, j ≠ i → x j = y j)
    (hinc : x i < y i) (hm : x i + y i < 2*z i) :
    sqN w (y-z) < sqN w (x-z) := by
  rw [sq_sum,sq_sum]
  have h : w i * ((y-z) i)^2 < w i * ((x-z) i)^2 := by
    apply mul_lt_mul_of_pos_left _ (hw i)
    simp only [Pi.sub_apply]
    nlinarith only [mul_pos (sub_pos.mpr hinc) (sub_pos.mpr hm)]
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ _,h⟩
  by_cases hj : j = i
  · subst j
    exact h.le
  · simp only [Pi.sub_apply,hrest j hj,le_refl]

end Kasumi.CaseForce
#print axioms Kasumi.CaseForce.same_target
#print axioms Kasumi.CaseForce.coordinate_sq
#print axioms Kasumi.CaseForce.closer_single
