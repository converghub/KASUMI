import MomentPerturb

/-! Common worst case under weak inequalities, including sensors with a kink in the last derivative. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable (h : Shape a.lo N D) (hl : b.lo=a.lo) (hb : b.lo < b.hi)
    (hn : 2≤N) (hp : Pair N S T) (hm : |lastGap N S T|≤amplitude b N)

include h hl hb hn hp hm
theorem compare_signed : diff D S T ≤ extremum b N D := by
  apply sub_nonpos.mp
  apply drop_eps (v:=extremum b N pole-diff pole S T)
  intro e he
  have hv := noisy_signed (perturbed a.strong h he) hl hb hn hp hm
  rw [join_diff,join_ring] at hv
  linarith only [hv]

theorem compare_abs : |diff D S T| ≤ extremum b N D := by
  have hm' : |lastGap N T S|≤amplitude b N := by
    rw [lastGap,abs_sub_comm]
    exact hm
  have hv := compare_signed h hl hb hn (swapped hp) hm'
  rw [diff_swap,neg_le] at hv
  exact abs_le.mpr ⟨hv,compare_signed h hl hb hn hp hm⟩

omit hl hb hm
theorem oriented_nonneg (ha : a.lo < a.hi) (hg : inverse T ≤ inverse S) : 0≤diff D S T := by
  apply neg_nonpos.mp
  apply drop_eps (v:=diff pole S T)
  intro e he
  have hx := perturbed a.strong h he
  have hv := (comparison ha hn (restricted_chain hx) (restricted_anti hx) hp hg).1
  rw [join_diff] at hv
  linarith only [hv]

theorem wide_abs (ha : a.lo < a.hi) : |diff D S T|≤extremum a N D := by
  rcases le_total (inverse T) (inverse S) with hs|hs
  · rw [abs_of_nonneg (oriented_nonneg h hn hp ha hs)]
    apply sub_nonpos.mp
    apply drop_eps (v:=extremum a N pole-diff pole S T)
    intro e he
    have hx := perturbed a.strong h he
    have hv := (comparison ha hn (restricted_chain hx) (restricted_anti hx) hp hs).2
    rw [join_diff,join_ring] at hv
    linarith only [hv]
  rw [←abs_neg,←diff_swap D S T,abs_of_nonneg (oriented_nonneg h hn (swapped hp) ha hs)]
  apply sub_nonpos.mp
  apply drop_eps (v:=extremum a N pole-diff pole T S)
  intro e he
  have hx := perturbed a.strong h he
  have hv := (comparison ha hn (restricted_chain hx) (restricted_anti hx) (swapped hp) hs).2
  rw [join_diff,join_ring] at hv
  linarith only [hv]

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.compare_signed
#print axioms Kasumi.Buried.Moment.compare_abs
#print axioms Kasumi.Buried.Moment.oriented_nonneg
#print axioms Kasumi.Buried.Moment.wide_abs
