import MomentPositivePart

/-! Pointwise domination for every real threshold by the same cosine pair, also when the moment constraint is saturated. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

theorem max_bent (a : Range) (s : ℝ) : Bent a (fun p => max (s-p) 0) := by
  intro x y z _ hx hy _
  have ht : 0≤z-x := sub_nonneg.mpr (hx.trans hy).le
  rw [mul_max_of_nonneg _ _ ht]
  simp only [mul_zero]
  apply max_le
  · linarith only [mul_le_mul_of_nonneg_left (le_max_left (s-x) (0:ℝ)) (sub_nonneg.mpr hy.le),
      mul_le_mul_of_nonneg_left (le_max_left (s-z) (0:ℝ)) (sub_nonneg.mpr hx.le)]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hy.le) (le_max_right _ _))
    (mul_nonneg (sub_nonneg.mpr hx.le) (le_max_right _ _))

theorem threshold_zero (s : ℝ) (N : ℕ) : threshold s N 0=hinge s N := by
  funext x
  simp [threshold]

theorem threshold_top (s : ℝ) (hn : 0<N) (x : ℝ) :
    threshold s N (N-1) x=N*max (s-x) 0 := by
  rw [threshold,hinge,Nat.sub_sub_self hn,Nat.choose_symm hn,Nat.choose_one_right,pow_one]

theorem threshold_profile (a : Range) (s : ℝ) (hn : 0<N) :
    Profile a N (threshold s N) := by
  refine ⟨threshold_smooth a s N,?_,?_⟩
  · intro x _ y _ h
    rw [threshold_top _ hn,threshold_top _ hn]
    exact mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_left h _) le_rfl) (by positivity)
  intro x y z hl hx hy hu
  simp only [threshold_top _ hn]
  linarith only [mul_le_mul_of_nonneg_left (max_bent a s x y z hl hx hy hu)
    (show 0≤(N:ℝ) by positivity)]

def truncated (S T : Train a) (N : ℕ) (s : ℝ) :=
  testSum S.points (hinge s N)-testSum T.points (hinge s N)

theorem threshold_diff (S T : Train a) (N : ℕ) (s : ℝ) :
    diff (threshold s N) S T=truncated S T N s := by
  rw [diff,threshold_zero]
  rfl

theorem stochastic (hn : 2≤N) (hp : Pair N S T) (hg : inverse T ≤ inverse S)
    (hl : b.lo=a.lo) (hb : b.lo < b.hi) (hh : b.hi≤a.hi)
    (hm : |lastGap N S T|≤amplitude b N ∨ a=b) (s : ℝ) :
    0 ≤ truncated S T N s ∧
    truncated S T N s ≤ truncated (ringTrain b N 0) (ringTrain b N Real.pi) N s := by
  have he := ordered_comparison (threshold_profile a s (by omega : 0<N)) hn hp hl hb hh hm hg
  rwa [extremum,threshold_diff,threshold_diff] at he

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.max_bent
#print axioms Kasumi.Buried.Moment.threshold_zero
#print axioms Kasumi.Buried.Moment.threshold_top
#print axioms Kasumi.Buried.Moment.threshold_profile
#print axioms Kasumi.Buried.Moment.threshold_diff
#print axioms Kasumi.Buried.Moment.stochastic
