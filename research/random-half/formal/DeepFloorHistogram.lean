import DeepFloorResidual
import DeepFloorBands

noncomputable section
namespace Kasumi.Grid.Deep.Spread
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Tide Large.Cert


def dist (r i : ℕ) := r-(i+1) + (i-r)
def refund (r i : ℕ) := 625 - (dist r i)^2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem refund_cap : every (fun r => decide (acc (refund r) 80 ≤ 21450)) 81 = true := by
  decide +kernel

theorem refund_sum (r : ℕ) (hr : r ≤ 80) :
    ∑ i : Place, (refund r (i.2-turn).val:ℝ) ≤ 128*21450 := by
  have h : acc (refund r) 80 ≤ 21450 := of_decide_eq_true (test refund_cap r (by omega))
  rw [acc_nat] at h
  rw [Tide.profile_sum (fun i => (refund r i:ℝ))]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num)

theorem slot (a c v : ℝ) (n : ℕ) : ∃ r ≤ n,
    (r = 0 ∨ a+c*r ≤ v) ∧ (r = n ∨ v ≤ a+c*(r+1:ℝ)) := by
  induction n with
  | zero => exact ⟨0,le_rfl,Or.inl rfl,Or.inl rfl⟩
  | succ n ih =>
    rcases le_total (a+c*(n+1:ℝ)) v with h|h
    · exact ⟨n+1,le_rfl,Or.inr (by simpa using h),Or.inl rfl⟩
    obtain ⟨r,hr,ha,hb⟩ := ih
    refine ⟨r,by omega,ha,Or.inr ?_⟩
    rcases hb with rfl|hb
    · exact h
    exact hb

theorem spacing {a c v : ℝ} (hc : 0 ≤ c) {r : ℕ}
    (hl : r = 0 ∨ a+c*r ≤ v) (hu : r = 80 ∨ v ≤ a+c*(r+1:ℝ))
    (i : ℕ) (hi : i < 80) :
    625*c^2 ≤ (a+c*(i+1:ℝ)-v)^2 + c^2 * refund r i := by
  have ht : (dist r i:ℝ)*c ≤ |a+c*(i+1:ℝ)-v| := by
    rcases lt_trichotomy i r with h|h|h
    · have hh := hl.resolve_left (by omega)
      rw [dist,Nat.sub_eq_zero_of_le h.le,add_zero,Nat.cast_sub h]
      push_cast
      linarith only [hh,neg_le_abs (a+c*(i+1:ℝ)-v)]
    · simp [dist,h]
    have hh := hu.resolve_left (by omega)
    rw [dist,Nat.sub_eq_zero_of_le (by omega : r ≤ i+1),zero_add,Nat.cast_sub h.le]
    linarith only [hh,le_abs_self (a+c*(i+1:ℝ)-v)]
  have hh : (625:ℝ) ≤ dist r i ^ 2 + (refund r i:ℝ) := by
    exact_mod_cast (show 625 ≤ dist r i ^ 2 + refund r i by unfold refund; omega)
  have hw := pow_le_pow_left₀ (by positivity) ht 2
  rw [sq_abs] at hw
  linarith only [hw,mul_le_mul_of_nonneg_left hh (sq_nonneg c)]

end Kasumi.Grid.Deep.Spread
#print axioms Kasumi.Grid.Deep.Spread.refund_cap
#print axioms Kasumi.Grid.Deep.Spread.refund_sum
#print axioms Kasumi.Grid.Deep.Spread.slot
#print axioms Kasumi.Grid.Deep.Spread.spacing
