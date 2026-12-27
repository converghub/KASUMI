import BuriedFold

noncomputable section
namespace Kasumi.Buried.Extremal
open Polynomial Finset Set
open scoped Polynomial

open Real
variable {a : Range} {N : ℕ} (ha : a.lo < a.hi) (hn : 2 ≤ N)
include ha hn

theorem ring_larger : inverse (ringTrain a N π) < inverse (ringTrain a N 0) := by
  apply sub_pos.mp
  rw [inverse,inverse,separated_sums a N (by omega)]
  exact split_positive a N (by omega) ha

theorem ring_tight :
    Tight N (loc a.hi) (loc a.lo) (ringTrain a N 0).points (ringTrain a N π).points
      (cover a (innerNodes a N)) := by
  refine tight_of_small ha (by omega) (ring_count a N 0) (ring_count a N π)
    (ring_matches (by omega) 0 π) (ring_larger ha hn) _ ?_ (node_support a N (by omega))
  exact card_image_le.trans (by rw [Nat.card_Ioo,Nat.sub_zero])

theorem finite_gap {S T : Train a}
    (hs : S.points.length=N) (ht : T.points.length=N)
    (hm : Matches (N-1) S T) (hg : inverse T < inverse S)
    (small : ∃ U : Finset ℝ, U.card ≤ N-1 ∧
      ∀ p ∈ S.points ++ T.points, p ∈ Ioo a.lo a.hi → p ∈ U) :
    inverse S-inverse T = splitRate a N := by
  obtain ⟨U,hu,hv⟩ := small
  rw [same_gap (tight_of_small ha (by omega) hs ht hm hg U hu hv) (ring_tight ha hn)
    hg (ring_larger ha hn)]
  exact separated_sums a N (by omega)

end Kasumi.Buried.Extremal
#print axioms Kasumi.Buried.Extremal.ring_larger
#print axioms Kasumi.Buried.Extremal.ring_tight
#print axioms Kasumi.Buried.Extremal.finite_gap
