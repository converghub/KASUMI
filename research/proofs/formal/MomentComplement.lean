import MomentReverse

noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

def opposite (a b : Range) (hh : b.hi≤a.hi) : Range where
  lo := flip a b.hi
  hi := flip a b.lo
  strong := by unfold flip;linarith only [a.strong,hh]
  valid := sub_le_sub_left b.valid _

theorem opposite_amp (a b : Range) (hh : b.hi≤a.hi) (n : ℕ) :
    amplitude (opposite a b hh) n=amplitude b n := by
  have he : span (opposite a b hh)=span b := by
    simp only [span,opposite,flip];ring
  rw [amplitude,amplitude,he]

theorem opposite_mean (a b : Range) (hh : b.hi≤a.hi) :
    midpoint (opposite a b hh)=flip a (midpoint b) := by
  simp only [midpoint,opposite,flip];ring

theorem flip_admits {U V : Train a}
    (he : orientation U V N=orientation S T N) :
    |lastGap N U V|=|lastGap N S T| := by
  unfold orientation at he
  rw [mul_left_cancel₀ (by simp : (-1:ℝ)^N≠0) he]

theorem higher_mean (hn : 2≤N) (hp : Pair N S T)
    (hl : a.lo≤b.lo) (hh : b.hi=a.hi) (hm : |lastGap N S T|=amplitude b N) :
    mean S≤midpoint b := by
  obtain ⟨U,V,hq,he,hu,_⟩ := mirror hn hp
  let c := opposite a b hh.le
  have hc : c.lo=a.lo := by simp [c,opposite,flip,hh]
  have hw : c.hi≤a.hi := by change flip a b.lo≤a.hi;unfold flip;linarith only [hl]
  have hv : |lastGap N U V|=amplitude c N :=
    (flip_admits he).trans (hm.trans (opposite_amp _ _ _ _).symm)
  have ht := lower_mean hn hq hc hw hv
  rw [hu,show midpoint c=flip a (midpoint b) from opposite_mean ..] at ht
  unfold flip at ht;linarith only [ht]

theorem on_left (hn : 2≤N) (hp : Pair N S T) (hg : inverse T ≤ inverse S)
    (hl : b.lo=a.lo) (hb : b.lo<b.hi) (hh : b.hi≤a.hi)
    (hm : |lastGap N S T|=amplitude b N) (he : mean S=midpoint b) (s : ℝ) :
    truncated S T N s=truncated (ringTrain b N 0) (ringTrain b N Real.pi) N s := by
  obtain ⟨h₁,h₂⟩ := (isolated hn hp hg hl hb hh hm).mp he
  exact congrArg₂ (fun x y : ℝ => x-y) ((h₁.map (hinge s N)).sum_eq) ((h₂.map (hinge s N)).sum_eq)

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.opposite_amp
#print axioms Kasumi.Buried.Moment.opposite_mean
#print axioms Kasumi.Buried.Moment.flip_admits
#print axioms Kasumi.Buried.Moment.higher_mean
#print axioms Kasumi.Buried.Moment.on_left
