import GeneralShockField
import Mathlib.Tactic.FieldSimp

/-! A free, strictly supersonic upstream Mach number in the moving frame.
Parameterizing by the density ratio keeps the cubic entropy increment
explicit, including arbitrarily weak compressive waves. -/
noncomputable section

structure Kasumi.General.Shock.Strength where
  Q : ℝ
  supersonic : 1 < Q

namespace Kasumi.General.Shock.Strength

variable (q : Strength)

def R := 3 * q.Q^2 / (q.Q^2 + 2)
def up := (3 - q.R) * q.Q^2 / (4 * q.R)
def down := (3 * q.R - 1) * q.Q^2 / (4 * q.R^2)
def loss := (q.R - 1)^3 * q.Q^3 / (4 * q.R^2)
def work := q.Q * (q.R - 1) / 2

theorem Q_pos : 0 < q.Q := one_pos.trans q.supersonic

theorem compressive : 1 < q.R := by
  rw [R, lt_div_iff₀ (by positivity)]
  nlinarith [q.supersonic]

theorem R_pos : 0 < q.R := one_pos.trans q.compressive

theorem R_lt : q.R < 3 := by
  rw [R, div_lt_iff₀ (by positivity)]
  linarith

theorem ratio : (3 - q.R) * q.Q^2 = 2 * q.R := by
  unfold R
  field_simp
  ring

theorem up_eq : q.up = 1/2 := by
  rw [up, ratio]
  have h := q.R_pos.ne'
  field_simp
  ring

theorem down_pos : 0 < q.down := by
  have h := q.R_pos
  have a := q.Q_pos
  have b : 0 < 3 * q.R - 1 := by linarith [q.compressive]
  unfold down
  positivity

theorem entropy_gain : q.down / q.R - q.up = (q.R - 1)^3 * q.Q^2 / (4 * q.R^3) := by
  have h := q.R_pos.ne'
  unfold down up
  field_simp
  ring

theorem entropy_pos : 0 < q.down / q.R - q.up := by
  have h := q.R_pos
  have a := q.Q_pos
  have b := sub_pos.mpr q.compressive
  rw [entropy_gain]
  positivity

theorem loss_pos : 0 < q.loss := by
  have h := q.R_pos
  have a := q.Q_pos
  have b := sub_pos.mpr q.compressive
  unfold loss
  positivity

theorem work_pos : 0 < q.work :=
  div_pos (mul_pos q.Q_pos (sub_pos.mpr q.compressive)) zero_lt_two

end Kasumi.General.Shock.Strength
#print axioms Kasumi.General.Shock.Strength.Q_pos
#print axioms Kasumi.General.Shock.Strength.compressive
#print axioms Kasumi.General.Shock.Strength.R_pos
#print axioms Kasumi.General.Shock.Strength.R_lt
#print axioms Kasumi.General.Shock.Strength.ratio
#print axioms Kasumi.General.Shock.Strength.up_eq
#print axioms Kasumi.General.Shock.Strength.down_pos
#print axioms Kasumi.General.Shock.Strength.entropy_gain
#print axioms Kasumi.General.Shock.Strength.entropy_pos
#print axioms Kasumi.General.Shock.Strength.loss_pos
#print axioms Kasumi.General.Shock.Strength.work_pos
