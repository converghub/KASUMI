import BuriedRestrictedPair

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {N : ℕ} {S T : Train a}

open Extremal
def rebase (T : Train a) (b : Range) (hl : b.lo ≤ a.lo) (hh : a.hi ≤ b.hi) : Train b :=
  ⟨T.points,fun p hp => ⟨hl.trans (T.valid p hp).1,(T.valid p hp).2.trans hh⟩⟩

def limitHi (T : Train a) (v : ℝ) (hv : a.lo ≤ v) (hh : ∀ p ∈ T.points, p ≤ v) :
    Train ⟨a.lo,v,a.strong,hv⟩ :=
  ⟨T.points,fun p hp => ⟨(T.valid p hp).1,hh p hp⟩⟩

theorem single_value (S : Train a) (h : ∀ p ∈ S.points, p ≤ a.lo) :
    inverse S = S.points.length*invPressure a.lo := by
  rw [inverse,←test_constant,testSum,testSum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  rw [(h p hp).antisymm (S.valid p hp).1]

theorem nonconstant_pair (hs : S.points.length=N) (ht : T.points.length=N)
    (hg : inverse T < inverse S) :
    ∃ p ∈ S.points ++ T.points, a.lo < p := by
  by_contra! hx
  rw [single_value S (fun _ h => hx _ (List.mem_append_left _ h)),
      single_value T (fun _ h => hx _ (List.mem_append_right _ h)),hs,ht] at hg
  exact lt_irrefl _ hg

theorem peak (hs : S.points.length=N) (ht : T.points.length=N)
    (hg : inverse T < inverse S) :
    ∃ p ∈ S.points ++ T.points, a.lo < p ∧ ∀ q ∈ S.points ++ T.points, q ≤ p := by
  obtain ⟨p,hp,h⟩ := nonconstant_pair hs ht hg
  obtain ⟨v,hv,he⟩ := ((S.points++T.points).toFinset).exists_max_image id
    ⟨p,List.mem_toFinset.mpr hp⟩
  exact ⟨v,List.mem_toFinset.mp hv,h.trans_le (he p (List.mem_toFinset.mpr hp)),
    fun q hq => he q (List.mem_toFinset.mpr hq)⟩

theorem split_le {b : Range} (hl : b.lo ≤ a.lo) (hu : a.hi ≤ b.hi)
    (hb : b.lo < b.hi) (hn : 2 ≤ N) :
    splitRate a N ≤ splitRate b N := by
  rw [←separated_sums a N (by omega)]
  exact largest (A:=rebase (ringTrain a N 0) b hl hu)
    (B:=rebase (ringTrain a N π) b hl hu) hb hn (ring_count ..) (ring_count ..)
    (ring_matches (a:=a) (by omega : N-1 < N) 0 π)

end Kasumi.Buried
#print axioms Kasumi.Buried.single_value
#print axioms Kasumi.Buried.nonconstant_pair
#print axioms Kasumi.Buried.peak
#print axioms Kasumi.Buried.split_le
