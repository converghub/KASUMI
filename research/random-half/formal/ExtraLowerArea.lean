import ExtraLowerGauge

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
variable {H V : Label h w → ℝ} {A D R T a b : ℝ}

def send (H V : Label h w → ℝ) (p : Label h w) : Dir → ℝ
  | .N => H p
  | .S => - H (p.1-1,p.2)
  | .E => - V p
  | .W => V (p.1,p.2-1)

private theorem step_bound (hc : bounded H V A) {l u x : ℤ} (hl : l ≤ x) (hu : x ≤ u)
    (y : ℤ) (d : Dir) :
    send H V (point h w y x) d -
      (center H V l u (y+dy d) (x+dx d)-center H V l u y x)
    ≤ (dy d).natAbs*(((u-l:ℤ):ℝ)*A/2) := by
  cases d with
  | N =>
    simpa [dy,dx,send] using (abs_le.mp (center_approx hc hl hu y)).2
  | S =>
    have he := (abs_le.mp (center_approx hc hl hu (y-1))).1
    rw [sub_add_cancel] at he
    simp only [point,Int.cast_sub,Int.cast_one] at he
    simp only [send,dy,dx,add_zero,← sub_eq_add_neg,point,Int.natAbs_neg,
      Int.natAbs_one,Nat.cast_one,one_mul]
    rw [Int.cast_sub]
    linarith only [he]
  | E =>
    simp [send,dy,dx,center_next]
  | W =>
    have ht := center_next H V l u y (x-1)
    rw [sub_add_cancel] at ht
    simp only [point,Int.cast_sub,Int.cast_one] at ht
    simp only [send,dy,dx,add_zero,← sub_eq_add_neg,point,Int.natAbs_zero,Nat.cast_zero,zero_mul]
    linarith only [ht]

private theorem traverse (hc : bounded H V A) {l u x : ℤ} {L : List Dir}
    (hb : band l u x L) (y : ℤ) :
    Track.value march (send H V) (point h w y x) L -
      (center H V l u (y+net dy L) (x+net dx L)-center H V l u y x)
      ≤ ny L*(((u-l:ℤ):ℝ)*A/2) := by
  induction L generalizing y x with
  | nil => simp [net,Track.value,ny,countSteps]
  | cons d L ih =>
    have ht := ih hb.2.2 (y+dy d)
    have hs := step_bound hc hb.1 hb.2.1 y d
    rw [Track.value,net,net,← add_assoc,← add_assoc,march_point,
      show ny (d::L) = (dy d).natAbs + ny L from rfl,Nat.cast_add]
    linarith only [ht,hs]

/-- A closed walk that does not wind has circulation at most
the source bound times a quarter of the product of the two step counts. -/
theorem area (hc : bounded H V A) (ha : 0 ≤ A)
    {L : List Dir} (p : Label h w) (hy : net dy L = 0) (hx : net dx L = 0) :
    Track.value march (send H V) p L ≤ ny L * nx L * A / 4 := by
  obtain ⟨l,u,hb,hu⟩ := loop_band hx p.2.val
  have ht := traverse hc hb p.1.val
  have hp : point h w p.1.val p.2.val = p := by simp [point]
  rw [hx,hy,add_zero,add_zero,sub_self,sub_zero,hp] at ht
  have hu' : 2*((u-l:ℤ):ℝ) ≤ nx L := by exact_mod_cast hu
  have hh := mul_le_mul_of_nonneg_left hu' (show 0 ≤ ny L * A by positivity)
  exact ht.trans (by linarith only [hh])

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.area
