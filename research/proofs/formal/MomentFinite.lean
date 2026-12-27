import MomentExtension

noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

theorem finite_comparison (h : Profile a N D) (hc : FiniteSlope a (D (N-1)))
    (hn : 2≤N) (hp : Pair N S T) (hg : inverse T ≤ inverse S)
    (hl : b.lo=a.lo) (hb : b.lo < b.hi) (hh : b.hi ≤ a.hi)
    (hm : |lastGap N S T|≤amplitude b N ∨ a=b) :
    0≤diff D S T ∧ diff D S T≤extremum b N D := by
  have hx := continued_profile h hc
  have ha : a.lo < a.hi := hl ▸ hb.trans_le hh
  have he := same_diff h.toSmooth hn (b:=a) le_rfl le_rfl S T
  have hi := same_diff h.toSmooth hn hl.ge hh (ringTrain b N 0) (ringTrain b N Real.pi)
  rw [←he,extremum,←hi]
  refine ⟨oriented_nonneg hx hn hp ha hg,?_⟩
  rcases hm with hm|rfl
  · exact compare_signed hx hl hb hn hp hm
  exact (le_abs_self _).trans (wide_abs hx hn hp ha)

def pull (a : Range) (q x : ℝ) := (1-q)*x+q*a.hi
def compress (a : Range) (D : Jet) (q : ℝ) : Jet :=
  fun i x => (1-q)^i * D i (pull a q x)

variable {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1)
include hq
theorem pull_less (a : Range) (h : x<y) : pull a q x<pull a q y :=
  add_lt_add_right (mul_lt_mul_of_pos_left h (sub_pos.mpr hq.2)) _

omit hq in
theorem pull_hi (a : Range) : pull a q a.hi=a.hi := by
  unfold pull
  ring

theorem pull_lo (ha : a.lo<a.hi) : a.lo < pull a q a.lo := by
  unfold pull
  linarith only [mul_pos hq.1 (sub_pos.mpr ha)]

theorem pulls (hx : Admits a x) : Admits a (pull a q x) := by
  have hp := mul_le_mul_of_nonneg_left hx.1 (sub_pos.mpr hq.2).le
  have hr := mul_le_mul_of_nonneg_left hx.2 (sub_pos.mpr hq.2).le
  unfold pull
  constructor <;> linarith only [hp,hr,mul_le_mul_of_nonneg_left a.valid hq.1.le]

theorem pull_inside (hx : x ∈ Ioo a.lo a.hi) : pull a q x ∈ Ioo a.lo a.hi :=
  ⟨(pulls hq (a:=a) ⟨le_rfl,a.valid⟩).1.trans_lt (pull_less hq a hx.1),
    (pull_less hq a hx.2).trans_eq (pull_hi (q:=q) a)⟩

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.finite_comparison
#print axioms Kasumi.Buried.Moment.pull_less
#print axioms Kasumi.Buried.Moment.pull_hi
#print axioms Kasumi.Buried.Moment.pull_lo
#print axioms Kasumi.Buried.Moment.pulls
#print axioms Kasumi.Buried.Moment.pull_inside
