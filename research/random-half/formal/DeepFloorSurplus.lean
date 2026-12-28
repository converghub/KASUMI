import DeepFloorResidual
import ExtraLowerBarrier

noncomputable section
namespace Kasumi.Grid.Deep.Spread
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Extra.Multi
variable {v z b : ℝ} {n q t : ℕ}


def surplus (n q t : ℕ) (r : Totals) :=
  if balanced n (q+t) then r.count-2*max r.lo r.hi else 0

def bonus (n q t : ℕ) (v z b : ℝ) (r : Totals) :=
  if balanced n (q+t) then
    ((r.count:ℝ)-r.lo-r.hi)*max 0 (b-|target v 0 t-z|) else 0

theorem add_bonus (n q t : ℕ) (v z b : ℝ) (r s : Totals) :
    bonus n q t v z b (join r s) = bonus n q t v z b r + bonus n q t v z b s := by
  unfold bonus join
  split_ifs <;> push_cast <;> ring

theorem boost (r : Totals) (n q t : ℕ) (v z b y : ℝ)
    (hd : drive v 0 t z r + bonus n q t v z b r ≤ y)
    (hr : retreat v 0 t z r + bonus n q t v z b r ≤ y)
    (hc : v*credit r ≤ y) :
    v*credit r+b*surplus n q t r ≤ y := by
  by_cases h : balanced n (q+t) ∧ 2*max r.lo r.hi < r.count
  case neg =>
    have hs : surplus n q t r = 0 := by
      unfold surplus
      split_ifs with hb
      · exact Nat.sub_eq_zero_of_le (not_lt.mp fun hv => h ⟨hb,hv⟩)
      · rfl
    rwa [hs,Nat.cast_zero,mul_zero,add_zero]
  obtain ⟨hs,hc'⟩ := h
  let a := (r.count:ℝ)-2*max (r.lo:ℝ) r.hi
  have hl : (r.lo:ℝ) ≤ max (r.lo:ℝ) r.hi := le_max_left _ _
  have hu : (r.hi:ℝ) ≤ max (r.lo:ℝ) r.hi := le_max_right _ _
  have ha : 0 ≤ a := sub_nonneg.mpr (by exact_mod_cast hc'.le)
  have h0 : a ≤ (r.count:ℝ)-r.lo-r.hi := by unfold a; linarith only [hl,hu]
  have hf := mul_le_mul h0 (le_refl (max 0 (b-|target v 0 t-z|))) (le_max_left ..)
    (ha.trans h0)
  have hm := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (b-|target v 0 t-z|)) ha
  rw [credit,if_pos (by omega),surplus,if_pos hs,Nat.cast_sub hc'.le]
  simp only [drive,retreat,bonus,if_pos hs,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_max] at hd hr ⊢
  unfold a at hf hm
  rcases le_total z (target v 0 t) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hm hf hr
    linarith only [hr,hf,hm,mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr h)]
  rw [abs_of_nonpos (sub_nonpos.mpr h)] at hm hf hd
  linarith only [hd,hf,hm,mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr h)]

end Kasumi.Grid.Deep.Spread
#print axioms Kasumi.Grid.Deep.Spread.add_bonus
#print axioms Kasumi.Grid.Deep.Spread.boost
