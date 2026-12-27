import CubicWindowReduction

/-! The first cutoff from the general theory has an explicit radical expression in degree three. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {a b c h s t u w D E : ℝ}

def transition : ℝ := (9-2*√6)/19

theorem transition_bounds : 1/5<transition ∧ transition<1/4 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤6)
  have ht := Real.sqrt_nonneg (6:ℝ)
  unfold transition
  constructor <;> nlinarith only [hs,ht]

theorem transition_ratio : transition=((3-√6)/2)/(1+(3-√6)/2) := by
  rw [eq_div_iff (add_pos one_pos cubic_critical.1).ne',transition]
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤6)]

theorem transition_eq : 19*transition^2-18*transition+3=0 := by
  unfold transition
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤6)]

theorem before (hh : 0<h) (he : h≤transition) : Eligible 2 h := by
  rw [transition_ratio] at he
  exact (critical_width (by decide) cubic_critical ⟨hh,by
    rw [←transition_ratio] at he
    linarith only [he,transition_bounds.2]⟩).mpr he

theorem after (he : transition<h) (hh : h<1) : ¬Eligible 2 h := by
  have hp : 0<h := by linarith only [transition_bounds.1,he]
  rw [critical_width (by decide) cubic_critical ⟨hp,hh⟩,←transition_ratio]
  exact not_le_of_gt he

end Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.transition_bounds
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.transition_ratio
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.transition_eq
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.before
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.after
