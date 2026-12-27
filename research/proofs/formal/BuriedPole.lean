import BuriedStencil

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

def invPressure (x : ℝ) := 1/(x+3)
def panel (d : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, x => (x+3)*panel d n (x+d)

def separated (d : ℝ) (n : ℕ) (x : ℝ) :=
  ((n+1).factorial:ℝ)*d^(n+1)/panel d (n+2) x

variable (d : ℝ) (n : ℕ) (x : ℝ)

theorem far_end : panel d (n+1) x = panel d n x*(x+n*d+3) := by
  induction n generalizing x with
  | zero => simp [panel]
  | succ n ih =>
    rw [panel,ih,panel]
    push_cast
    ring

variable (hd : 0 < d) (hx : 1 < x)
include hd hx
theorem panel_pos : 0 < panel d n x := by
  induction n generalizing x with
  | zero => simp [panel]
  | succ n ih => rw [panel]; exact mul_pos (by linarith) (ih (x+d) (by linarith))

theorem separated_pos : 0 < separated d n x :=
  div_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos hd _))
    (panel_pos d _ x hd hx)

theorem split_pole : separated d n x - separated d n (x+d) = separated d (n+1) x := by
  have he := panel_pos d (n+1) (x+d) hd (by linarith)
  have hc : 0 < x+3 := by linarith
  have hv : 0 < x+((n+2:ℕ):ℝ)*d+3 := by have h := zero_lt_one.trans hx; positivity
  unfold separated
  rw [show panel d (n+2) x = (x+3)*panel d (n+1) (x+d) from rfl,
    show panel d (n+1+2) x = (x+3)*panel d (n+2) (x+d) from rfl,far_end d (n+1) (x+d)]
  rw [show x+d+((n+1:ℕ):ℝ)*d+3=x+((n+2:ℕ):ℝ)*d+3 by push_cast; ring]
  rw [Nat.factorial_succ (n+1),pow_succ d (n+1)]
  field_simp
  ring

theorem pole : gap d n invPressure x = separated d n x := by
  induction n generalizing x with
  | zero =>
    rw [level_zero,diff,invPressure,invPressure,separated,panel,panel,panel]
    have h0 : 0 < x+3 := by linarith
    have h1 : 0 < x+d+3 := by linarith
    norm_num
    field_simp
  | succ n ih =>
    rw [refine,ih _ hx,ih _ (by linarith),split_pole d n x hd hx]

end Kasumi.Buried
#print axioms Kasumi.Buried.far_end
#print axioms Kasumi.Buried.panel_pos
#print axioms Kasumi.Buried.separated_pos
#print axioms Kasumi.Buried.split_pole
#print axioms Kasumi.Buried.pole
