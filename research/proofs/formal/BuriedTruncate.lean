import BuriedWidthControl

/-! The upper endpoint in the compact optimization cannot be active after enlargement. The largest remaining support point then fixes a smaller exact range. -/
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
variable {b : Range} (hl : b.lo=a.lo) (hb : b.lo < b.hi)
   (hn : 2 ≤ N) (hs : S.points.length=N) (ht : T.points.length=N)
   (hm : Matches (N-1) S T) (h : |lastGap N S T| ≤ amplitude b N)
include hl hb hn hs ht hm h

theorem fit_peak (hg : inverse T < inverse S)
    (small : ∃ U : Finset ℝ, U.card ≤ N ∧
      ∀ p ∈ S.points ++ T.points, p ∈ Ioo a.lo a.hi → p ∈ U)
    (hupper : ∀ p ∈ S.points ++ T.points, p < a.hi) :
    inverse S-inverse T ≤ splitRate b N := by
  obtain ⟨v,hv,hlo,hhi⟩ := peak hs ht hg
  obtain ⟨U,hU,hu⟩ := small
  have hmem := hu v hv ⟨hlo,hupper v hv⟩
  let V : Range := ⟨a.lo,v,a.strong,hlo.le⟩
  let A : Train V := limitHi S v hlo.le (fun p hp => hhi p (List.mem_append_left _ hp))
  let B : Train V := limitHi T v hlo.le (fun p hp => hhi p (List.mem_append_right _ hp))
  refine fit_range (S:=A) (T:=B) hlo hn hs ht hm hg ?_ hl hb h
  refine ⟨U.erase v,?_,?_⟩
  · rw [card_erase_of_mem hmem]
    omega
  intro p hp hw
  exact mem_erase.mpr ⟨hw.2.ne,hu p hp ⟨hw.1,hw.2.trans (hupper v hv)⟩⟩

theorem noisy_reciprocal :
    inverse S-inverse T ≤ splitRate b N := by
  rcases le_or_gt (inverse S) (inverse T) with hv|hv
  · exact (sub_nonpos.mpr hv).trans (split_positive b N (by omega) hb).le
  let G := inverse S-inverse T
  let M := amplitude b N
  have hG : 0 < G := sub_pos.mpr hv
  have hM : 0 ≤ M := (abs_nonneg _).trans h
  let X := a.hi+1+M/G
  have hx : a.hi ≤ X := by unfold X; linarith only [div_nonneg hM hG.le]
  let C : Range := ⟨a.lo,X,a.strong,a.valid.trans hx⟩
  let S' := rebase S C le_rfl hx
  let T' := rebase T C le_rfl hx
  have hn' : 0 < N := by omega
  obtain ⟨A,B,hA,hB,hk,hd,hg,hfew⟩ :=
    restricted_pair (S:=S') (T:=T') hn' hs ht hm h
  have hm' : ∀ p ∈ A.points ++ B.points, p < C.hi := by
    intro p hp
    have he : p < M/G := cannot_escape hn' hA hB hk hG hg hd p hp
    change p < X
    unfold X
    linarith only [a.strong,a.valid,he]
  exact hg.trans (fit_peak hl hb hn hA hB hk hd (sub_pos.mp (hG.trans_le hg)) hfew hm')

end Kasumi.Buried
#print axioms Kasumi.Buried.fit_peak
#print axioms Kasumi.Buried.noisy_reciprocal
