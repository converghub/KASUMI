import BuriedRestricted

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
variable (hN : 0 < N) (hs : S.points.length=N) (ht : T.points.length=N)
  (hm : Matches (N-1) S T)
include hN hs ht hm

open Stationary
theorem restricted_pair {M : ℝ} (hM : |lastGap N S T| ≤ M) :
    ∃ A B : Train a, A.points.length=N ∧ B.points.length=N ∧ Matches (N-1) A B ∧
      |lastGap N A B| ≤ M ∧ inverse S-inverse T ≤ inverse A-inverse B ∧
      (∃ U : Finset ℝ, U.card ≤ N ∧ ∀ p ∈ A.points ++ B.points,
        p ∈ Ioo a.lo a.hi → p ∈ U) := by
  obtain ⟨x,h₁,h₂⟩ := as_coordinates S T hs ht
  have he : x ∈ restricted a N M := by
    refine ⟨(feasible_iff x S T h₁ h₂).mpr hm,?_⟩
    change |weighted signs _ x| ≤ M
    rw [signed_sum,h₁,h₂]
    exact hM
  obtain ⟨y,hy,hmax⟩ := (compact_restricted a N M).exists_isMaxOn ⟨x,he⟩
    ((continuous_objective a signs (N-1)).mono fun _ hy => hy.1)
  let A := from_row y hy.1 true
  let B := from_row y hy.1 false
  refine ⟨A,B,count_row ..,count_row ..,(feasible_iff y A B rfl rfl).mp hy.1,?_,?_,?_⟩
  · rw [show lastGap N A B = _ from last_defect a N y hy.1]
    exact hy.2
  · have hv : weighted signs invPressure x ≤ weighted signs invPressure y := hmax he
    rw [signed_sum,signed_sum,h₁,h₂] at hv
    exact hv
  obtain ⟨U,hU,hv⟩ := restricted_support y hy hN hmax
  refine ⟨U,hU,?_⟩
  intro p hp h
  obtain ⟨i,rfl⟩ := (joint_mem y p).mp hp
  exact hv i h

end Kasumi.Buried
#print axioms Kasumi.Buried.restricted_pair
