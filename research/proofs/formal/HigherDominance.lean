import HigherDirection

/-! For every indistinguishable pair there is one cosine pair harder for every probe and worse for every target, without choosing a finite sample of functions. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

theorem sign_diff (h : Response a N D) (ha : a.lo<a.hi) (hn : 2≤N)
    (hp : Pair N S T) (hg : inverse T ≤ inverse S) : 0≤diff D S T := by
  have h₁ : Smooth a (N+1) D :=
    ⟨fun i hi => h.smooth.cont i (by omega),fun i hi => h.smooth.der i (by omega)⟩
  rw [peano hn hp h₁]
  exact mul_nonneg (Nat.cast_nonneg _) (intervalIntegral.integral_nonneg a.valid
    fun z hz => mul_nonneg (h.sign z hz) (density_nonneg ha hn hp hg z))

theorem extremes (ha : a.lo<a.hi) (hn : 2≤N) (hp : Pair N S T)
    (hv : Admits a v) (he : |lastGap N S T|=mass a N v) :
    (∀ D, Probe a N D → arc a N D v ≤ |diff D S T|) ∧
    (∀ D, Target a N D → |diff D S T| ≤ arc a N D v) := by
  rcases le_total (inverse T) (inverse S) with hg|hg
  · constructor
    · exact fun _ h => (measure_minimum h hn hp hv he hg).trans (le_abs_self _)
    intro D h
    rw [abs_of_nonneg (sign_diff h.toResponse ha hn hp hg)]
    exact target_maximum h hn hp hv he hg
  have hs : |lastGap N T S|=mass a N v := by rw [lastGap,abs_sub_comm];exact he
  constructor
  · intro D h
    rw [←abs_neg,←diff_swap]
    exact (measure_minimum h hn (swapped hp) hv hs hg).trans (le_abs_self _)
  intro D h
  rw [←abs_neg,←diff_swap,abs_of_nonneg (sign_diff h.toResponse ha hn (swapped hp) hg)]
  exact target_maximum h hn (swapped hp) hv hs hg

theorem simultaneous (ha : a.lo<a.hi) (hn : 2≤N) (hp : Pair N S T) :
    ∃ v, Admits a v ∧ |lastGap N S T|=mass a N v ∧
    (∀ D, Probe a N D → arc a N D v ≤ |diff D S T|) ∧
    (∀ D, Target a N D → |diff D S T| ≤ arc a N D v) := by
  obtain ⟨c,hl,hh,he⟩ := calibrate hn (length_bound hn hp ha)
  have hv : Admits a c.hi := ⟨hl ▸ c.valid,hh⟩
  have hm : |lastGap N S T|=mass a N c.hi := by rw [mass,exact_chart hl,he]
  exact ⟨_,hv,hm,extremes ha hn hp hv hm⟩

end Kasumi.Buried.Moment.Higher
#print axioms Kasumi.Buried.Moment.Higher.sign_diff
#print axioms Kasumi.Buried.Moment.Higher.extremes
#print axioms Kasumi.Buried.Moment.Higher.simultaneous
