import MomentStability
import MomentCharacterization

noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range}

def loss (N : ℕ) (b c : Range) (m G p : ℝ) :=
  deficit N b c m G (pole N p) (pole (N+1) p)

theorem pole_smooth (a : Range) (m : ℕ) : Smooth a m pole where
  cont i _ _ hx := (pole_regular i (a.strong.trans_le hx.1)).continuousAt.continuousWithinAt
  der i _ _ hx := (pole_regular i (a.strong.trans hx.1)).hasDerivAt

theorem pole_limits (i : ℕ) (z : ℝ) (hz : Admits a z) :
    pole i z ∈ Icc (pole i a.hi) (pole i a.lo) := by
  have ha := a.strong.trans_le a.valid
  have ht := strong hz
  exact ⟨(pole_decreasing i).antitoneOn ht ha hz.2,
    (pole_decreasing i).antitoneOn a.strong ht hz.1⟩

variable (hn : 2≤N) (hp : Pair N S T)
    (hl : b.lo=a.lo) (hb : b.lo<b.hi) (hh : b.hi≤a.hi)
    (hc : c.lo=b.lo) (hw : c.hi≤b.hi) (hm : |lastGap N S T|=amplitude c N)
    (hM : |lastGap N S T|≤amplitude b N)
include hn hp hl hb hh hc hw hm hM

theorem one_side (hg : inverse T ≤ inverse S) :
    splitRate b N-(inverse S-inverse T) ∈
      Icc (loss N b c (mean S) |lastGap N S T| a.hi)
          (loss N b c (mean S) |lastGap N S T| a.lo) := by
  rw [←pole_value hn,←pole_diff]
  exact stability hn hp hg hl hb hh hc hw hm hM (pole_smooth a _) (pole_limits _) (pole_limits _)

theorem reciprocal :
    splitRate b N-|inverse S-inverse T| ∈
      Icc (loss N b c (mean S) |lastGap N S T| a.hi)
          (loss N b c (mean S) |lastGap N S T| a.lo) := by
  rcases le_total (inverse T) (inverse S) with hg|hg
  · rw [abs_of_nonneg (sub_nonneg.mpr hg)]
    exact one_side hn hp hl hb hh hc hw hm hM hg
  have hr : |lastGap N T S|=|lastGap N S T| := abs_sub_comm _ _
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hg),(same_mean hn hp),←hr]
  exact one_side hn (swapped hp) hl hb hh hc hw (hr.trans hm) (hr.trans_le hM) hg

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.pole_smooth
#print axioms Kasumi.Buried.Moment.pole_limits
#print axioms Kasumi.Buried.Moment.one_side
#print axioms Kasumi.Buried.Moment.reciprocal
