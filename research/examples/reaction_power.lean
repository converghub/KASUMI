import reaction_balance

/-! Pressure work plus irreversible shock heat excludes the reversible
compression term. Large negative receiver speeds can produce strong shocks,
but the pressure work then offsets the heat. The upper bound on their sum
depends only on the inlet speed and area. -/
noncomputable section
namespace Kasumi.Reaction
open Finset

theorem shock_work_limit (r : ℝ) : heat r ≤ push r * (r/2) := by
  rcases le_total r 0 with h|h
  · rw [(closed h).1,(closed h).2,zero_mul]
  · unfold heat
    rw [max_eq_left h]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [mul_nonneg (push_nonneg r) h]

theorem net_inlet_limit (u w : ℝ) :
    push (u-w)*w + heat (u-w) ≤ push (2*max u 0) * max u 0 := by
  have hu := le_max_left u 0
  have hp := le_max_right u 0
  rcases le_total (u-w) 0 with hr|hr
  · rw [(closed hr).1,(closed hr).2,zero_mul,zero_add]
    exact mul_nonneg (push_nonneg _) hp
  have he : push (u-w)*w + heat (u-w) ≤ push (u-w) * (u-(u-w)/2) := by
    linarith only [shock_work_limit (u-w)]
  refine he.trans ?_
  rcases le_total (u-w) (2*max u 0) with h|h
  · exact (mul_le_mul_of_nonneg_left (by linarith : u-(u-w)/2 ≤ max u 0)
      (push_nonneg (u-w))).trans (mul_le_mul_of_nonneg_right (push_mono h) hp)
  · exact (mul_nonpos_of_nonneg_of_nonpos (push_nonneg _) (by linarith)).trans
      (mul_nonneg (push_nonneg _) hp)

namespace Law
variable (l : Law)

def cap := l.area * (push (2*max l.wind 0) * max l.wind 0)

theorem net_bound (w : ℝ) : l.load w * w + l.shock w ≤ l.cap := by
  rw [load,shock,cap,mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (net_inlet_limit _ _) l.aperture

end Law

namespace Grid
variable {I R : Type} [Fintype I] [Fintype R] (g : Grid I R)

def cap := ∑ j, (g.law j).cap

theorem supply_bound (w : I → ℝ) : g.work w + g.shockRate w ≤ g.cap := by
  rw [work,shockRate,cap,← sum_add_distrib]
  exact sum_le_sum fun j _ => (g.law j).net_bound _

theorem mechanics_nonneg (x v : I → ℝ) : 0 ≤ g.mechanics x v :=
  add_nonneg (sum_nonneg fun i _ => div_nonneg
    (mul_nonneg (g.positive.le.trans (g.bound i)) (sq_nonneg _)) (by norm_num))
    (sum_nonneg fun j _ => (g.law j).energy_nonneg _)

theorem component_bound (x v : I → ℝ) (i : I) :
    g.mass i * (v i)^2/2 ≤ g.mechanics x v := by
  have hi (j : I) (_ : j ∈ univ) : 0 ≤ g.mass j * (v j)^2/2 :=
    div_nonneg (mul_nonneg (g.positive.le.trans (g.bound j)) (sq_nonneg _)) (by norm_num)
  exact (single_le_sum hi (mem_univ i)).trans (le_add_of_nonneg_right
    (sum_nonneg fun j _ => (g.law j).energy_nonneg _))

theorem step_bound {h : ℝ} (hh : 0 ≤ h) {x v w : I → ℝ} (hw : g.residual h x v w = 0) :
    g.mechanics (shift h x w) (reflect v w) + h*g.heating w ≤
      g.mechanics x v + h*g.cap := by
  have he := g.balance h x v w
  simp only [hw,Pi.zero_apply,zero_mul,sum_const_zero,add_zero] at he
  linarith only [he,mul_le_mul_of_nonneg_left (g.supply_bound w) hh]

theorem velocity_bound {h : ℝ} (hh : 0 ≤ h) {x v w : I → ℝ}
    (hw : g.residual h x v w = 0) (i : I) :
    |reflect v w i| ≤ Real.sqrt (2*(g.mechanics x v + h*g.cap) / g.mass i) := by
  have he := (g.component_bound (shift h x w) (reflect v w) i).trans
    ((le_add_of_nonneg_right (mul_nonneg hh (g.heating_nonneg w))).trans (g.step_bound hh hw))
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,le_div_iff₀ (g.positive.trans_le (g.bound i))]
  linarith only [he]

end Grid
end Kasumi.Reaction
end
#print axioms Kasumi.Reaction.shock_work_limit
#print axioms Kasumi.Reaction.net_inlet_limit
#print axioms Kasumi.Reaction.Law.net_bound
#print axioms Kasumi.Reaction.Grid.supply_bound
#print axioms Kasumi.Reaction.Grid.mechanics_nonneg
#print axioms Kasumi.Reaction.Grid.component_bound
#print axioms Kasumi.Reaction.Grid.step_bound
#print axioms Kasumi.Reaction.Grid.velocity_bound
