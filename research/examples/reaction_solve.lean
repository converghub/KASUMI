import reaction_operator
import reaction_minimum

/-! Each positive time step has exactly one coupled midpoint even
at onset of a shock. A computed vector can be arbitrary. -/
noncomputable section
namespace Kasumi.Reaction.Grid
open Finset

variable {I R : Type} [Fintype I] [Fintype R] (g : Grid I R) {h : ℝ}

theorem well_posed (hh : 0 < h) (x v : I → ℝ) :
    ∃! w, g.residual h x v w = 0 := by
  have hm := g.strong hh x v
  have ha := mul_pos (by norm_num : (0 : ℝ) < 2) g.positive
  obtain ⟨w,hw⟩ := root_of_action (g.residual h x v) (g.action h x v)
    (g.action_cont h x v) (g.action_line h x v) ha hm
  exact ⟨w,hw,fun _ hz => root_unique ha hm hz hw⟩

def midpoint (hh : 0 < h) (x v : I → ℝ) :=
  Classical.choose (g.well_posed hh x v).exists

theorem midpoint_eq (hh : 0 < h) (x v : I → ℝ) :
    g.residual h x v (g.midpoint hh x v) = 0 :=
  Classical.choose_spec (g.well_posed hh x v).exists

theorem midpoint_iff (hh : 0 < h) (x v w : I → ℝ) :
    g.residual h x v w = 0 ↔ w = g.midpoint hh x v :=
  ⟨fun he => (g.well_posed hh x v).unique he (g.midpoint_eq hh x v),
    fun he => he.symm ▸ g.midpoint_eq hh x v⟩

def radius (h : ℝ) (x v w : I → ℝ) :=
  (∑ i, |g.residual h x v w i|) / (2*g.lower)

theorem local_bound (hh : 0 < h) (x v w : I → ℝ) (i : I) :
    |w i - g.midpoint hh x v i| ≤ g.radius h x v w :=
  root_error (mul_pos (by norm_num) g.positive) (g.strong hh x v)
    (g.midpoint_eq hh x v) w i

theorem norm_bound (hh : 0 < h) (x v w : I → ℝ) :
    (2*g.lower)^2 * (∑ i, (w i - g.midpoint hh x v i)^2) ≤
      ∑ i, (g.residual h x v w i)^2 :=
  root_error_sq (mul_pos (by norm_num) g.positive) (g.strong hh x v)
    (g.midpoint_eq hh x v) w

theorem fields (hh : 0 < h) (x v w : I → ℝ) (i : I) :
    |shift h x w i - shift h x (g.midpoint hh x v) i| ≤ h * g.radius h x v w ∧
    |reflect v w i - reflect v (g.midpoint hh x v) i| ≤ 2 * g.radius h x v w := by
  simp only [shift,reflect,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    add_sub_add_left_eq_sub,sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos hh,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact ⟨mul_le_mul_of_nonneg_left (g.local_bound hh x v w i) hh.le,
    mul_le_mul_of_nonneg_left (g.local_bound hh x v w i) (by norm_num)⟩

end Kasumi.Reaction.Grid
end
#print axioms Kasumi.Reaction.Grid.well_posed
#print axioms Kasumi.Reaction.Grid.midpoint_eq
#print axioms Kasumi.Reaction.Grid.midpoint_iff
#print axioms Kasumi.Reaction.Grid.local_bound
#print axioms Kasumi.Reaction.Grid.norm_bound
#print axioms Kasumi.Reaction.Grid.fields
