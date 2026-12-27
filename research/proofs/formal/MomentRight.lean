import MomentComplement

/-! Among pairs of the same magnitude, the right-anchored cosine pair gives the other extremal CDF. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable (hn : 2≤N) (hp : Pair N S T) (hg : inverse T ≤ inverse S)
    (hl : a.lo≤b.lo) (hb : b.lo<b.hi) (hh : b.hi=a.hi)
    (hm : |lastGap N S T|=amplitude b N)
include hn hp hg hl hb hh hm

theorem on_right (s : ℝ) :
    truncated (ringTrain b N 0) (ringTrain b N Real.pi) N s ≤ truncated S T N s := by
  let c := opposite a b hh.le
  have hc : c.lo=a.lo := by simp [c,opposite,flip,hh]
  have hc' : c.lo<c.hi := sub_lt_sub_left hb _
  have hw : c.hi≤a.hi := by change flip a b.lo≤a.hi;unfold flip;linarith only [hl]
  have hca : amplitude c N=amplitude b N := opposite_amp ..
  let A := rebase (ringTrain b N 0) a hl hh.le
  let B := rebase (ringTrain b N Real.pi) a hl hh.le
  have hu : Pair N A B := widen (pair_ring b hn) hl hh.le
  obtain ⟨X,Y,hxy,hx,_,h₁⟩ := mirror hn hp
  obtain ⟨U,V,huv,hy,hv,h₂⟩ := mirror hn hu
  have he : orientation S T N=amplitude c N := (oriented hn hp hg).trans (hm.trans hca.symm)
  have he' : orientation A B N=amplitude c N := (cosine_oriented hb hn).trans hca.symm
  have hz : mean U=midpoint c := by
    rw [hv,show mean A=midpoint b from cosine_mean b hn 0]
    exact (opposite_mean ..).symm
  have hw₁ := (hx.trans he).symm ▸ (cosine_mass hc' hn).le
  have hw₂ := (hy.trans he').symm ▸ (cosine_mass hc' hn).le
  have hk := on_left hn huv ((signed_equiv hn huv).2.mp hw₂) hc hc' hw
    ((as_gap hn huv hw₂).trans (hy.trans he')) hz (flip a s)
  have ht := (stochastic hn hxy ((signed_equiv hn hxy).2.mp hw₁) hc hc' hw
    (.inl ((as_gap hn hxy hw₁).trans (hx.trans he)).le) (flip a s)).2
  rw [←hk] at ht
  change truncated A B N s ≤ _
  linarith only [h₁ s,h₂ s,ht,he,he']

theorem right_part (h : Smooth a (N+2) D) :
    ∃ z, Admits a z ∧ diff D S T-extremum b N D=
      ((N:ℝ)+1)*|lastGap N S T| *(midpoint b-mean S)*D (N+1) z := by
  rw [←cosine_mean b hn 0,hm,←cosine_oriented hb hn]
  exact horizontal h hn (widen (b:=a) (pair_ring b hn) hl hh.le) hp
    ((cosine_oriented hb hn).trans ((oriented hn hp hg).trans hm).symm)
    (on_right hn hp hg hl hb hh hm)

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.on_right
#print axioms Kasumi.Buried.Moment.right_part
