import MomentLimit

/-! Uniform comparison on a compact interval. The normalized derivative of order N−1 need only be continuous, decreasing in the weak sense and convex, even with unbounded edge slopes. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}
variable (h : Profile a N D) (hn : 2≤N) (hp : Pair N S T)
    (hl : b.lo=a.lo) (hb : b.lo < b.hi) (hh : b.hi ≤ a.hi)
    (hm : |lastGap N S T|≤amplitude b N ∨ a=b)
include h hn hp hl hb hh hm

theorem ordered_comparison (hg : inverse T ≤ inverse S) :
    0≤diff D S T ∧ diff D S T≤extremum b N D := by
  have ha : a.lo<a.hi := by rw [←hl];exact hb.trans_le hh
  have h₀ : 0<N := by omega
  have hs := diff_limit h h₀ (b:=a) le_rfl le_rfl S T
  have ht := diff_limit h h₀ hl.ge hh (ringTrain b N 0) (ringTrain b N Real.pi)
  have he : ∀ᶠ q in 𝓝[>] (0:ℝ), 0≤diff (compress a D q) S T ∧
      diff (compress a D q) S T≤extremum b N (compress a D q) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with q hq
    exact finite_comparison (pull_profile hq h) (upper_slope ha h hq) hn hp hg hl hb hh hm
  exact ⟨ge_of_tendsto hs (he.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto hs ht (he.mono fun _ h => h.2)⟩

theorem compact_comparison :
    |diff D S T| ≤ extremum b N D := by
  rcases le_total (inverse T) (inverse S) with hs|hs
  · have hv := ordered_comparison h hn hp hl hb hh hm hs
    rw [abs_of_nonneg hv.1]
    exact hv.2
  have hm' : |lastGap N T S| ≤ amplitude b N ∨ a=b := by
    rw [lastGap,abs_sub_comm]
    exact hm
  have hv := ordered_comparison h hn (swapped hp) hl hb hh hm' hs
  rw [←abs_neg,←diff_swap D S T,abs_of_nonneg hv.1]
  exact hv.2

omit hp hm
theorem attained :
    ∃ U V : Train a, Pair N U V ∧ |lastGap N U V|=amplitude b N ∧
      diff D U V=extremum b N D ∧
      ∀ S T : Train a, Pair N S T → |lastGap N S T|≤amplitude b N ∨ a=b →
        |diff D S T| ≤ diff D U V := by
  let U := rebase (ringTrain b N 0) a hl.ge hh
  let V := rebase (ringTrain b N Real.pi) a hl.ge hh
  exact ⟨U,V,widen (b:=a) (pair_ring b hn) hl.ge hh,last_ring (a:=b) (by omega),rfl,
    fun _ _ hp hm => compact_comparison h hn hp hl hb hh hm⟩

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.ordered_comparison
#print axioms Kasumi.Buried.Moment.compact_comparison
#print axioms Kasumi.Buried.Moment.attained
