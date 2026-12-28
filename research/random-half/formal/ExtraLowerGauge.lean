import ExtraLowerLine
import ExtraLowerBand

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
variable {H V : Label h w → ℝ} {A D R T a b : ℝ}

def bounded (H V : Label h w → ℝ) (A : ℝ) : Prop :=
  ∀ y x, |H (y,x+1)-H (y,x) + (V (y+1,x)-V (y,x))| ≤ A

def gauge (H V : Label h w → ℝ) (r y x : ℤ) : ℝ :=
  Line.primitive (fun t => H (point h w t r)) y +
    Line.primitive (fun t => V (point h w y t)) r -
    Line.primitive (fun t => V (point h w y t)) x

def excess (H V : Label h w → ℝ) (r y x : ℤ) : ℝ :=
  H (point h w y x) - (gauge H V r (y+1) x - gauge H V r y x)

theorem gauge_next (H V : Label h w → ℝ) (r y x : ℤ) :
    gauge H V r y (x+1) - gauge H V r y x = -V (point h w y x) := by
  unfold gauge
  linarith only [Line.step (fun t => V (point h w y t)) x]

theorem excess_zero (H V : Label h w → ℝ) (r y : ℤ) : excess H V r y r = 0 := by
  unfold excess gauge
  linarith only [Line.step (fun t => H (point h w t r)) y]

theorem excess_slope (hc : bounded H V A) (r y x : ℤ) :
    |excess H V r y (x+1) - excess H V r y x| ≤ A := by
  have he : excess H V r y (x+1) - excess H V r y x =
      H (point h w y (x+1))-H (point h w y x) +
        (V (point h w (y+1) x)-V (point h w y x)) := by
    unfold excess
    linarith only [gauge_next H V r (y+1) x,gauge_next H V r y x]
  rw [he]
  simpa only [point,Int.cast_add,Int.cast_one] using hc y x

def center (H V : Label h w → ℝ) (l u y x : ℤ) : ℝ :=
  (gauge H V l y x + gauge H V u y x)/2

theorem center_next (H V : Label h w → ℝ) (l u y x : ℤ) :
    center H V l u y (x+1)-center H V l u y x = -V (point h w y x) := by
  unfold center
  linarith only [gauge_next H V l y x,gauge_next H V u y x]

theorem center_approx (hc : bounded H V A) {l u x : ℤ} (hl : l ≤ x) (hu : x ≤ u) (y : ℤ) :
    |H (point h w y x) - (center H V l u (y+1) x-center H V l u y x)| ≤
      ((u-l:ℤ):ℝ)*A/2 := by
  have h1 := Line.forward (excess_slope hc l y) (excess_zero H V l y) hl
  have h2 := Line.backward (excess_slope hc u y) (excess_zero H V u y) hu
  unfold excess at h1 h2
  rw [abs_le] at h1 h2 ⊢
  push_cast at h1 h2 ⊢
  unfold center
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.center_next
#print axioms Kasumi.Grid.Extra.center_approx
