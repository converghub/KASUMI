import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
For a fixed mass of ideal gas, let x be the new volume divided by the old
volume.  I and J are the old and new *extensive* internal energies.
The new isentropic pressure times the old volume is
(γ - 1) I x^(-γ).  No velocity or time-step hypothesis enters this file.
-/

noncomputable section
namespace Kasumi.Thermo
open Real
variable {γ x I J : ℝ}

theorem floor_pos (hx : 0 < x) (hI : 0 < I) :
    0 < I * x ^ (1 - γ) :=
  mul_pos hI (rpow_pos_of_pos hx _)

/-- The entropy margin in energy units is a rescaled Bernoulli remainder. -/
theorem work_gap (hx : 0 < x) (I γ : ℝ) :
    I - ((γ - 1) * I * x ^ (-γ)) * (x - 1) - I * x ^ (1 - γ) =
      I * x ^ (-γ) * (x ^ γ - (1 + γ * (x - 1))) := by
  rw [sub_eq_add_neg (1 : ℝ) γ, rpow_add hx, rpow_one]
  rw [mul_sub (I * x ^ (-γ)), mul_assoc I, ← rpow_add hx, neg_add_cancel, rpow_zero]
  ring

theorem work_gt (hγ : 1 < γ) (hx : 0 < x) (hI : 0 < I) (hne : x ≠ 1) :
    I * x ^ (1 - γ) < I - ((γ - 1) * I * x ^ (-γ)) * (x - 1) := by
  have h := one_add_mul_self_lt_rpow_one_add (show -1 ≤ x - 1 by linarith only [hx])
    (sub_ne_zero.mpr hne) hγ
  rw [show 1 + (x - 1) = x by ring] at h
  rw [← sub_pos, work_gap hx]
  exact mul_pos (mul_pos hI (rpow_pos_of_pos hx _)) (sub_pos.mpr h)

theorem work_ge (hγ : 1 < γ) (hx : 0 < x) (hI : 0 < I) :
    I * x ^ (1 - γ) ≤ I - ((γ - 1) * I * x ^ (-γ)) * (x - 1) := by
  by_cases he : x = 1
  · simp [he]
  exact (work_gt hγ hx hI he).le

/-- At fixed mass the log expression is the specific entropy change divided by c_v.
Positivity of J is part of the test, since Real.log is total. -/
theorem entropy_iff (hx : 0 < x) (hI : 0 < I) :
    I * x ^ (1 - γ) ≤ J ↔ 0 < J ∧ 0 ≤ log (J / I) + (γ - 1) * log x := by
  have hp := floor_pos (γ := γ) hx hI
  constructor
  · intro h
    have hJ := hp.trans_le h
    refine ⟨hJ, ?_⟩
    rw [← log_le_log_iff hp hJ, log_mul hI.ne' (rpow_pos_of_pos hx _).ne',
      log_rpow hx] at h
    rw [log_div hJ.ne' hI.ne']
    linarith only [h]
  · rintro ⟨hJ, h⟩
    rw [log_div hJ.ne' hI.ne'] at h
    rw [← log_le_log_iff hp hJ, log_mul hI.ne' (rpow_pos_of_pos hx _).ne',
      log_rpow hx]
    linarith only [h]

end Kasumi.Thermo

#print axioms Kasumi.Thermo.floor_pos
#print axioms Kasumi.Thermo.work_gap
#print axioms Kasumi.Thermo.work_gt
#print axioms Kasumi.Thermo.work_ge
#print axioms Kasumi.Thermo.entropy_iff
