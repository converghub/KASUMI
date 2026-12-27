import BalancedHeat

/-! The centred comparison spectrum automatically lies within the measured pressure interval. No extra assumption on the width of the original supports is needed. -/
noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

theorem center_fits (hn : 2≤N) (hp : Pair N S T)
    (hc : x=a.lo) (hx : x≤y) (hy : y≤a.hi)
    (he : |lastGap N S T|=amplitude ⟨x,y,hc.symm ▸ a.strong,hx⟩ N) :
    a.lo+(y-x)/2≤mean S ∧ mean S≤a.hi-(y-x)/2 := by
  let b : Range := ⟨x,y,hc.symm ▸ a.strong,hx⟩
  have hu := lower_mean hn hp (b:=b) hc hy he
  let c := opposite a b hy
  have hc₁ : a.lo≤c.lo := by
    change a.lo≤a.lo+a.hi-y;linarith only [hy]
  have hc₂ : c.hi=a.hi := by change a.lo+a.hi-x=a.hi;linarith only [hc]
  have hh := higher_mean hn hp hc₁ hc₂ (he.trans (opposite_amp a b hy N).symm)
  rw [show midpoint c=flip a (midpoint b) from opposite_mean ..] at hh
  simp only [b,flip,midpoint] at hu hh
  constructor <;> linarith only [hu,hh,hc]

theorem center_exists (hn : 2≤N) (hp : Pair N S T) (hG : 0 < |lastGap N S T|) :
    ∃ b : Range, b.lo<b.hi ∧ a.lo≤b.lo ∧ b.hi≤a.hi ∧
      |lastGap N S T|=amplitude b N ∧ mean S=midpoint b := by
  have h₀ : a.lo<a.hi := by
    rcases le_total (inverse T) (inverse S) with hg|hg
    · apply nonflat hn hp
      rw [oriented hn hp hg];exact hG
    apply nonflat hn (swapped hp)
    rw [oriented hn (swapped hp) hg,lastGap,abs_sub_comm]
    exact hG
  obtain ⟨c,hc,hh,he⟩ := calibrate hn (length_bound hn hp h₀)
  have h₁ : c.lo<c.hi := by
    rcases c.valid.eq_or_lt with h|h
    · exact (hG.ne (he.trans (collapsed h pole (by omega : 0<N)).2).symm).elim
    exact h
  obtain ⟨hl,hu⟩ := center_fits hn hp hc c.valid hh he
  let x := mean S-(c.hi-c.lo)/2
  let y := mean S+(c.hi-c.lo)/2
  have hx : a.lo≤x := by unfold x;linarith only [hl]
  have hy : y≤a.hi := by unfold y;linarith only [hu]
  have hv : x<y := by unfold x y;linarith only [h₁]
  let b : Range := ⟨x,y,a.strong.trans_le hx,hv.le⟩
  refine ⟨b,hv,hx,hy,?_,?_⟩
  · have hs : span c=span b := by simp only [b,x,y,span];ring
    rw [he,amplitude,amplitude,hs]
  simp only [midpoint,b,x,y];ring

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.center_fits
#print axioms Kasumi.Buried.Moment.Balanced.center_exists
