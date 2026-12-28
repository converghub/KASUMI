import DeepFloorSurplus
import DeepFloorWeightedTree

noncomputable section
namespace Kasumi.Grid.Deep.Spread
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
variable {I : Type} [DecidableEq I] {U : Finset I} {p : ℕ} {f : I → ℝ}
open Extra.Multi
variable {v z b : ℝ} {n q t : ℕ}
variable (q : ℕ) (t : ℕ) (y z : ℝ) (a : Finset I → ℝ)
    (ha : ∀ A, a A = z) (hv : ∑ i ∈ U, f i = v*U.card)
    (hn : 1000 ≤ U.card) (hb : b^2 ≤ 11/200*power (fun i => f i-v) U)
include ha hv hn hb


theorem paid_row (r : Row) :
    let i : Row := ⟨r.x,r.w*U.card.choose (q+r.x)⟩
    let d := z-y-v*q
    payment v 0 d i + bonus U.card q t v d b (item t i) ≤ weigh f y q U a r := by
  let i : Row := ⟨r.x,r.w*U.card.choose (q+r.x)⟩
  let d := z-y-v*q
  change payment v 0 d i + bonus U.card q t v d b (item t i) ≤ _
  have ordinary : payment v 0 d i ≤ weigh f y q U a r := by
    have hs := constant U f q y z [r] a ha hv
    simpa only [sample,List.map_cons,List.map_nil,Multi.total,add_zero] using hs
  have hzero : bonus U.card q t v d b (item t i) ≠ 0 → balanced U.card (q+r.x) ∧ t=r.x := by
    intro he
    by_cases ht : t=r.x
    · subst t
      exact ⟨by by_contra h; apply he; exact if_neg h,rfl⟩
    exfalso
    apply he
    rcases lt_or_gt_of_ne ht with h|h
    · simp [bonus,item,i,h,not_lt.mpr h.le]
    simp [bonus,item,i,h,not_lt.mpr h.le]
  by_cases h : bonus U.card q t v d b (item t i) = 0
  · rwa [h,add_zero]
  obtain ⟨hp,ht⟩ := hzero h
  subst t
  simp only [payment,bonus,if_pos hp,item,i,lt_self_iff_false,if_false,Nat.cast_zero,sub_zero]
  rw [← mul_add,← max_add_add_left,add_zero,add_sub_cancel]
  rcases le_total b |target v 0 r.x-d| with hh|hh
  · rw [max_eq_left hh]
    exact ordinary
  rw [max_eq_right hh]
  have hr := deviation hv hn hp hb (z-y)
  have he (A : Finset I) : amount f A-(z-y) = reading f y A-a A := by
    rw [ha,amount,reading]; ring
  simp_rw [he] at hr
  simpa only [weigh,Nat.cast_mul,mul_assoc] using
    mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) r.w)

theorem paid (s : Book) :
    Multi.total (payment v 0 (z-y-v*q)) (sample U.card q s) +
      bonus U.card q t v (z-y-v*q) b (count t (sample U.card q s)) ≤
        Multi.total (weigh f y q U a) s := by
  induction s with
  | nil => simp [sample,Multi.total,count,bonus]
  | cons r s ih =>
    simp only [sample,List.map_cons,Multi.total,count,add_bonus,add_add_add_comm] at ih ⊢
    exact add_le_add (paid_row q t y z a ha hv hn hb r) ih

theorem credit_extra (hv' : 0 ≤ v) (s : Book) :
    v*credit (count t (sample U.card q s)) +
      b*surplus U.card q t (count t (sample U.card q s)) ≤
        Multi.total (weigh f y q U a) s := by
  have h := paid q t y z a ha hv hn hb s
  obtain ⟨hd,hr⟩ := costs (m:=0) (z:=z-y-v*q) (t:=t) hv' (sample U.card q s)
  exact boost _ U.card q t v (z-y-v*q) b _
    ((add_le_add_right hd _).trans h) ((add_le_add_right hr _).trans h)
    ((credit_le hv' _ _ _ _).trans (constant U f q y z s a ha hv))

end Kasumi.Grid.Deep.Spread
#print axioms Kasumi.Grid.Deep.Spread.paid_row
#print axioms Kasumi.Grid.Deep.Spread.credit_extra
