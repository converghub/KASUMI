import MomentEndpoints

/-! If the two cosine rows had the same value then every ordered pair would be a maximizer, contradicting the amplitude on a proper subinterval. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable (ha : a.lo < a.hi) (hN : 2≤N) (hd : Chain a N D) (hc : Cap a D N 0)

include ha hN hd hc
theorem zero_forces (h : extremum a N D=0) (hp : Pair N S T) (hg : inverse T < inverse S) :
    |lastGap N S T|=amplitude a N := by
  obtain ⟨x,h₁,h₂⟩ := as_coordinates S T hp.left hp.right
  have hx := ordered_mem h₁ h₂ hN hp hg.le
  have hl := (signed_level h₁ h₂ hN hp).1.mpr hg
  have hm : IsMaxOn (weighted signs (D 0)) (orderedSet a N) x := by
    intro y hy
    change weighted signs (D 0) y ≤ weighted signs (D 0) x
    rw [all_zero ha hN hd hc h _ hy,all_zero ha hN hd hc h _ hx]
  have hs := optimal_ordered hN hd hc x hx hl (.inr hm)
  have hs' : small (N-1) S T := by
    unfold small at hs
    rw [←show S.points=(from_row x hx.1 true).points from h₁.symm,
        ←show T.points=(from_row x hx.1 false).points from h₂.symm] at hs
    exact hs
  exact interior_max ha hN hp.left hp.right hp.matches' hg hs'

theorem extremum_ne : extremum a N D≠0 := by
  intro h
  let b : Range := ⟨a.lo,(a.lo+a.hi)/2,a.strong,by linarith only [ha]⟩
  have hb : b.lo < b.hi := by change a.lo < (a.lo+a.hi)/2; linarith only [ha]
  have hu : b.hi < a.hi := by change (a.lo+a.hi)/2 < a.hi; linarith only [ha]
  let S := rebase (ringTrain b N 0) a le_rfl hu.le
  let T := rebase (ringTrain b N Real.pi) a le_rfl hu.le
  have hp : Pair N S T := ⟨ring_count ..,ring_count ..,
    (pair_ring b hN).matches'⟩
  have he := zero_forces ha hN hd hc h hp (ring_larger hb hN)
  have hq : |lastGap N S T|=amplitude b N := last_ring (a:=b) (by omega)
  exact not_le_of_gt hu (amplitude_le (a:=a) (b:=b) rfl (he.symm.trans hq).le (by omega))

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.zero_forces
#print axioms Kasumi.Buried.Moment.extremum_ne
