import MomentBand

/-! Compact support under a last-moment constraint. The comparison interval can be strictly smaller than the original pressure range. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

theorem fits_shorter (hl : b.lo=a.lo) (hn : 2≤N) (hp : Pair N S T)
    (hg : inverse T < inverse S) (h : |lastGap N S T| ≤ amplitude b N)
    (hu : small N S T) (he : ∀ p ∈ S.points ++ T.points, p < a.hi) :
    ∃ A B : Train b, A.points=S.points ∧ B.points=T.points ∧ Pair N A B := by
  obtain ⟨v,hv,hlo,hhi⟩ := peak hp.left hp.right hg
  obtain ⟨U,hU,hw⟩ := hu
  have hmem := hw v hv ⟨hlo,he v hv⟩
  let V : Range := ⟨a.lo,v,a.strong,hlo.le⟩
  let A : Train V := limitHi S v hlo.le (fun p hh => hhi p (List.mem_append_left _ hh))
  let B : Train V := limitHi T v hlo.le (fun p hh => hhi p (List.mem_append_right _ hh))
  have hs : small (N-1) A B := by
    refine ⟨U.erase v,?_,?_⟩
    · rw [card_erase_of_mem hmem]
      omega
    exact fun p hz hx => mem_erase.mpr ⟨hx.2.ne,hw p hz ⟨hx.1,hx.2.trans (he v hv)⟩⟩
  have ht := interior_max (S:=A) (T:=B) hlo hn hp.left hp.right hp.matches' hg hs
  have hv' : V.hi ≤ b.hi := amplitude_le (a:=V) (b:=b) hl (ht.symm.trans_le h) (by omega)
  exact ⟨rebase A b hl.le hv',rebase B b hl.le hv',rfl,rfl,⟨hp.left,hp.right,hp.matches'⟩⟩

theorem widen (hp : Pair N S T) (hl : b.lo ≤ a.lo) (hr : a.hi ≤ b.hi) :
    Pair N (rebase S b hl hr) (rebase T b hl hr) :=
  ⟨hp.left,hp.right,hp.matches'⟩

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.fits_shorter
#print axioms Kasumi.Buried.Moment.widen
