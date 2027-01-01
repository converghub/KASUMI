import reaction_solve
import reaction_bracket

/-! Certified differences with the same start. Each candidate is tested
against its own equation. The bounds remain meaningful when coefficients
are changed by a finite amount. -/
noncomputable section
namespace Kasumi.Reaction
open Finset

theorem push_expands {r s : ℝ} (hr : 0 ≤ r) (hs : r ≤ s) :
    s - r ≤ push s - push r := by
  unfold push
  rw [max_eq_left hr,max_eq_left (hr.trans hs)]
  linarith only [mul_le_mul_of_nonneg_right (mach_mono hr hs) hr,
    mul_le_mul_of_nonneg_right (mach_one (hr.trans hs)) (sub_nonneg.mpr hs)]

/-- The pressure jump is at least as sensitive as the receiver speed
on the compressing branch. The opposite branch is flat. -/
theorem pressure_gap {u w z : ℝ} (hw : 0 ≤ u+w) (hz : 0 ≤ u+z) :
    |w-z| ≤ |push (u+w) - push (u+z)| := by
  rw [abs_le]
  constructor
  · have h := neg_le_abs (push (u+w) - push (u+z))
    rcases le_total z w with he|he
    · linarith only [he,abs_nonneg (push (u+w) - push (u+z))]
    · linarith only [h,push_expands hw (add_le_add_left he u)]
  · rcases le_total w z with he|he
    · linarith only [he,abs_nonneg (push (u+w) - push (u+z))]
    · linarith only [le_abs_self (push (u+w) - push (u+z)),push_expands hz (add_le_add_left he u)]

theorem gap {a b x y e d : ℝ} (ha : |x-a| ≤ e) (hb : |y-b| ≤ d) :
    max 0 (|x-y|-e-d) ≤ |a-b| := by
  apply max_le (abs_nonneg _)
  linarith only [abs_sub_le x a y,abs_sub_le a b y,ha,hb,abs_sub_comm b y]

theorem port_gap {a b x y e d u : ℝ} (ha : |x-a| ≤ e) (hb : |y-b| ≤ d)
    (hx : e ≤ u+x) (hy : d ≤ u+y) :
    max 0 (|x-y|-e-d) ≤ |push (u+a) - push (u+b)| := by
  exact (gap ha hb).trans (pressure_gap (by linarith only [hx,ha,le_abs_self (x-a)])
    (by linarith only [hy,hb,le_abs_self (y-b)]))

namespace Grid
variable {I R : Type} [Fintype I] [Fintype R] (g k : Grid I R) {h : ℝ}

/-- This squared test requires neither evaluating a real square root
nor trusting the floating point stopping rule. -/
def Covers (h : ℝ) (x v w : I → ℝ) (e : ℝ) :=
  0 ≤ e ∧ ∑ i, (g.residual h x v w i)^2 ≤ (2*g.lower*e)^2

theorem certified (hh : 0 < h) {x v w : I → ℝ} {e : ℝ} (he : g.Covers h x v w e)
    (i : I) : |w i-g.midpoint hh x v i| ≤ e := by
  have h0 : 0 < 2*g.lower := mul_pos (by norm_num) g.positive
  apply (sq_le_sq₀ (abs_nonneg _) he.1).mp
  rw [sq_abs]
  apply le_of_mul_le_mul_left _ (pow_pos h0 2)
  have hm := (g.norm_bound hh x v w).trans he.2
  rw [mul_pow (2*g.lower) e] at hm
  exact (mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun j => (w j-g.midpoint hh x v j)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)) (sq_nonneg _)).trans hm

theorem enclosed (hh : 0 < h) {x v w : I → ℝ} {e : ℝ} (he : g.Covers h x v w e)
    (j : R) :
    (g.law j).Bracket (g.applyB (g.midpoint hh x v) j) (g.applyB w j)
      ((∑ i, |g.B j i|)*e) :=
  g.row_bracket (fun i => (abs_sub_comm _ _).le.trans (g.certified hh he i)) j

theorem intervention (hh : 0 < h) {x v w z : I → ℝ} {e d : ℝ}
    (he : g.Covers h x v w e) (hd : k.Covers h x v z d) (i : I) :
    let a := g.midpoint hh x v
    let b := k.midpoint hh x v
    let δ := max 0 (|w i-z i|-e-d)
    δ ≤ |a i-b i| ∧
    h*δ ≤ |shift h x a i-shift h x b i| ∧
    2*δ ≤ |reflect v a i-reflect v b i| := by
  dsimp only
  have hm := gap (g.certified hh he i) (k.certified hh hd i)
  refine ⟨hm,?_,?_⟩
  · simp only [shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_add_left_eq_sub,
      ← mul_sub,abs_mul,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left hm hh.le
  · simp only [reflect,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_sub_sub_cancel_right,
      ← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left hm (by norm_num)

theorem port_intervention (hh : 0 < h) {x v w z : I → ℝ} {e d u : ℝ}
    (he : g.Covers h x v w e) (hd : k.Covers h x v z d) (i : I)
    (ha : e ≤ u+w i) (hb : d ≤ u+z i) :
    max 0 (|w i-z i|-e-d) ≤
      |push (u+g.midpoint hh x v i) - push (u+k.midpoint hh x v i)| :=
  port_gap (g.certified hh he i) (k.certified hh hd i) ha hb

end Grid
end Kasumi.Reaction
end

#print axioms Kasumi.Reaction.push_expands
#print axioms Kasumi.Reaction.pressure_gap
#print axioms Kasumi.Reaction.gap
#print axioms Kasumi.Reaction.port_gap
#print axioms Kasumi.Reaction.Grid.certified
#print axioms Kasumi.Reaction.Grid.enclosed
#print axioms Kasumi.Reaction.Grid.intervention
#print axioms Kasumi.Reaction.Grid.port_intervention
