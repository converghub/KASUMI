import MomentCurve
import MomentTrim

/-! Sharp signed and absolute bound for a class of functions with the same pair of attaining rows for every last-moment budget. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}
variable (h : Curve a.lo N D) (hl : b.lo=a.lo) (hb : b.lo < b.hi)
    (hn : 2≤N) (hp : Pair N S T) (hm : |lastGap N S T|≤amplitude b N)
include h hl hb hn hp hm

theorem noisy_signed : diff D S T ≤ extremum b N D := by
  have hd : Curve b.lo N D := hl.symm ▸ h
  rcases le_or_gt (diff D S T) 0 with hg|hg
  · exact hg.trans (positive_extremum hb hn (restricted_chain hd) (restricted_anti hd)).le
  obtain ⟨c,hc,hcr⟩ := h.decay
  let G := diff D S T
  let M := amplitude b N
  have hM : 0≤M := (abs_nonneg _).trans hm
  let X := a.hi+1+M/(G/c)
  have hx : a.hi<X := by unfold X; linarith only [div_nonneg hM (div_pos hg hc).le]
  let A : Range := ⟨a.lo,X,a.strong,a.valid.trans hx.le⟩
  have ha : A.lo < A.hi := a.valid.trans_lt hx
  have hc' : Curve A.lo N D := h
  have hp' := widen hp (b:=A) le_rfl hx.le
  obtain ⟨U,V,hu,ht,hw,hf⟩ := band_maximum hn (restricted_chain hc') (restricted_strong hc') hp' hm
  have hu' := direction hc' ha hn hu (hg.trans_le hw)
  have he : ∀ p ∈ U.points ++ V.points, p<A.hi := by
    intro p he
    have h₁ : p<M/(G/c) := below_peak hc' hc hcr ha hn hu ht hg hw p he
    change p < X
    unfold X
    linarith only [h₁,a.strong,a.valid]
  obtain ⟨Y,Z,hy,hz,hq⟩ := fits_shorter (a:=A) (b:=b) hl hn hu hu' ht hf he
  have hv := universal hb hn (restricted_chain hd) (restricted_anti hd) hq
  unfold diff at hv
  rw [hy,hz] at hv
  exact hw.trans ((le_abs_self _).trans hv)

theorem noisy : |diff D S T|≤extremum b N D := by
  have hm' : |lastGap N T S| ≤ amplitude b N := by
    rw [lastGap,abs_sub_comm]
    exact hm
  have hv := noisy_signed h hl hb hn (swapped hp) hm'
  rw [diff_swap,neg_le] at hv
  exact abs_le.mpr ⟨hv,noisy_signed h hl hb hn hp hm⟩

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.noisy_signed
#print axioms Kasumi.Buried.Moment.noisy
