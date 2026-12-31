import ImpactHeat

/-! Relate both orientations to the same two scalar functions. -/
noncomputable section
namespace Kasumi.Impact
open Coupled NormalTrace FrontHeat

structure Front (a : Fluid) (d s : ℝ) (l r : State Axis) : Prop where
  law : Oriented a.g axis s l r
  reversible : revBoth a.g axis s l r = a.work d
  irreversible : shockBoth a.g axis s l r = a.heat d

theorem front_of_flux {a : Fluid} {d s : ℝ} {l r : State Axis}
    (h : Oriented a.g axis s l r)
    (hw : flux a.g axis s r - flux a.g axis s l = a.input d)
    (hh : shockBoth a.g axis s l r = a.heat d) : Front a d s l r := by
  refine ⟨h,?_,hh⟩
  rw [Fluid.work,←hw,(splitBoth h).1,hh,add_sub_cancel_right]

variable (a : Fluid) {d : ℝ}

namespace Fluid

theorem right_front (hd : 0 < d) (u w : ℝ) :
    Front a d (u+a.s d) ((a.post d hd.le).state (u+a.v d) w) (a.state u w) := by
  have h := a.forward hd u w
  have hj := a.mass_up d 1 u w
  simp only [one_mul,neg_one_mul] at hj
  apply front_of_flux h
  · have hp := (a.post d hd.le).flux_eq (u+a.v d) w (u+a.s d)
    rw [a.post_P,(admissibility.mp h).1.mass] at hp
    rw [show (a.post d hd.le).g = a.g from rfl] at hp
    rw [a.flux_eq,hp,←a.source hd.le]
    ring
  have hp : ¬ ((a.post d hd.le).state (u+a.v d) w).p ≤ (a.state u w).p := by
    change ¬ (a.post d hd.le).P ≤ a.P
    rw [a.post_P]
    linarith
  rw [shockBoth,if_neg hp]
  apply a.heat_eq
  rw [reverse_j,hj,neg_neg]

theorem left_front (hd : 0 < d) (u w : ℝ) :
    Front a d (u-a.s d) (a.state u w) ((a.post d hd.le).state (u-a.v d) w) := by
  have h := a.backward hd u w
  apply front_of_flux h
  · have hp := (a.post d hd.le).flux_eq (u-a.v d) w (u-a.s d)
    rw [a.post_P,←(admissibility.mp h).1.mass] at hp
    rw [show (a.post d hd.le).g = a.g from rfl] at hp
    rw [a.flux_eq,hp,←a.source hd.le]
    ring
  have hp : (a.state u w).p ≤ ((a.post d hd.le).state (u-a.v d) w).p := by
    change a.P ≤ (a.post d hd.le).P
    rw [a.post_P]
    linarith
  rw [shockBoth,if_pos hp]
  apply a.heat_eq
  simpa only [neg_one_mul,←sub_eq_add_neg,neg_neg,one_mul] using a.mass_up d (-1) u w

end Fluid

end Kasumi.Impact
#print axioms Kasumi.Impact.front_of_flux
#print axioms Kasumi.Impact.Fluid.right_front
#print axioms Kasumi.Impact.Fluid.left_front
