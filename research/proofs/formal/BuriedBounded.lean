import BuriedTail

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

theorem reciprocal_bound :
    |inverse S-inverse T| * product S ≤ |lastGap N S T| := by
  have hl := same_penultimate hN hs ht hm
  have he : (inverse S-inverse T)*product S = inverse T*(product T-product S) := by
    linear_combination hl
  have hv := inv_bounds T.points (fun p hp => strong (T.valid p hp))
  rw [ht] at hv
  rw [←abs_of_pos (product_pos S),←abs_mul,he,abs_mul,gap_abs hN hs ht hm,
    abs_of_nonneg (show 0 ≤ inverse T from hv.1)]
  exact mul_le_mul_of_nonneg_right hv.2 (abs_nonneg _)

theorem cannot_escape {G M : ℝ} (hg : 0 < G)
    (hg' : G ≤ inverse S-inverse T) (hM : |lastGap N S T| ≤ M) (p : ℝ)
    (hp : p ∈ S.points ++ T.points) : p < M/G := by
  have hb : |inverse S-inverse T| * (p+3) ≤ |lastGap N S T| := by
    rcases List.mem_append.mp hp with h|h
    · exact (mul_le_mul_of_nonneg_left (each_pressure S p h) (abs_nonneg _)).trans
        (reciprocal_bound hN hs ht hm)
    have he := reciprocal_bound hN ht hs (fun i hi => (hm i hi).symm)
    rw [abs_sub_comm, lastGap, abs_sub_comm (powers T.points N)] at he
    exact (mul_le_mul_of_nonneg_left (each_pressure T p h) (abs_nonneg _)).trans he
  have hx : Admits a p := (List.mem_append.mp hp).elim (S.valid p) (T.valid p)
  have hz : 0 ≤ p+3 := by linarith only [positive hx]
  have hm' := mul_le_mul_of_nonneg_right (hg'.trans (le_abs_self _)) hz
  apply (lt_div_iff₀ hg).mpr
  linarith only [hm',hb,hM,hg]

end Kasumi.Buried
#print axioms Kasumi.Buried.reciprocal_bound
#print axioms Kasumi.Buried.cannot_escape
