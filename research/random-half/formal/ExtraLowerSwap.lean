import ExtraLowerAccount
import ExtraLowerArea

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
open Track
variable {H V : Label h w → ℝ} {A D R T a b : ℝ}
  {p : Label h w} {d e : Dir} {L : List Dir} {n : ℕ}


def opposite : Dir → Dir
  | .N => .S
  | .S => .N
  | .E => .W
  | .W => .E

theorem around (p : Label h w) (d : Dir) : march (march p d) (opposite d) = p := by
  cases d <;> simp [opposite,march,dy,dx,← sub_eq_add_neg]

theorem reverse_pay (H V : Label h w → ℝ) (p : Label h w) (d : Dir) :
    send H V (march p d) (opposite d) = -send H V p d := by
  cases d <;> simp [send,opposite,march,dy,dx,← sub_eq_add_neg]

theorem commute (p : Label h w) (d e : Dir) : march (march p d) e = march (march p e) d := by
  simp only [march,add_right_comm]

theorem shift_end (p : Label h w) (d : Dir) (L : List Dir) :
    finish march (march p d) L = march (finish march p L) d := by
  induction L generalizing p with
  | nil => rfl
  | cons e L ih =>
    rw [finish,finish,commute p d e,ih]

set_option maxHeartbeats 400000 in
theorem swap (hc : bounded H V A) (p : Label h w) (d e : Dir) :
    send H V p d + send H V (march p d) e ≤ send H V p e + send H V (march p e) d + A := by
  rcases p with ⟨y,x⟩
  have h1 := abs_le.mp (hc y x)
  have h2 := abs_le.mp (hc (y-1) x)
  have h3 := abs_le.mp (hc y (x-1))
  have h4 := abs_le.mp (hc (y-1) (x-1))
  simp only [sub_add_cancel] at h2 h3 h4
  cases d <;> cases e <;> simp [send,march,dy,dx,← sub_eq_add_neg] <;>
    linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2]

theorem cross (hc : bounded H V A) (p : Label h w) (d : Dir) (L : List Dir) :
    send H V p d + value march (send H V) (march p d) L ≤
      value march (send H V) p L + send H V (finish march p L) d + L.length*A := by
  induction L generalizing p with
  | nil => simp [value,finish]
  | cons e L ih =>
    rw [value,value,finish,commute p d e,List.length_cons]
    push_cast
    linarith only [swap hc p d e,ih (march p e)]

def reduced (H V : Label h w → ℝ) (R T : ℝ) (p : Label h w) (d : Dir) :=
  send H V p d - stepFee R T d

theorem reduced_sum (H V : Label h w → ℝ) (R T : ℝ) (p : Label h w) (L : List Dir) :
    value march (reduced H V R T) p L =
      value march (send H V) p L - (R*ny L+T*nx L) := by
  unfold reduced
  rw [value_sub march (send H V) (fun _ d => stepFee R T d),fee_sum]

theorem no_pair (hc : bounded H V A) (he : L.length*A ≤ 2*stepFee R T d)
    (hb : Best march (reduced H V R T) p (d::L++[opposite d])) : False := by
  have hu := hb L (by simp; omega) (by simp [finish_append,finish,shift_end,around])
  rw [value_append,value,value,value,finish,shift_end] at hu
  have hf : stepFee R T (opposite d) = stepFee R T d := by
    cases d <;> simp [opposite,stepFee,dy,dx]
  unfold reduced at hu
  rw [hf,reverse_pay] at hu
  have h1 := reduced_sum H V R T p L
  have h2 := reduced_sum H V R T (march p d) L
  unfold reduced at h1 h2
  linarith only [he,hu,cross hc p d L,h1,h2]

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.cross
#print axioms Kasumi.Grid.Extra.no_pair
