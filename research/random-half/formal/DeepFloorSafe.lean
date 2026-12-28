import DeepFloorChannel

noncomputable section
namespace Kasumi.Grid.Deep.Tide
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window Band
variable {D : Plan} {Q : Bool → ℝ} {d e : ℝ}


variable (v : D.Valid Q)
include v

theorem amp_pos {x : ℕ} (hx : x < 512) : 0 ≤ D.amp x :=
  sum_nonneg fun j _ => (v.scan (x+1) hx).gain j

theorem extra_pos {x : ℕ} (hx : x ≤ 512) : 0 ≤ D.U x :=
  sum_nonneg fun j _ => mul_nonneg ((v.scan _ hx).gain j) (v.Mpos j)

theorem safe {y x : ℕ} (hy : y ≤ 1024) (hx : x ≤ 512) :
    (1-liftY y)*D.wall x + liftY y*(|D.F x - D.lean Q x| + (D.H x + D.lean Q x)) +
      Rim.slope y * D.U x ≤ 1 := by
  let b := liftY y
  let U := D.wall x
  let V := |D.F x - D.lean Q x| + (D.H x + D.lean Q x)
  let W := D.U x
  change (1-b)*U + b*V + Rim.slope y*W ≤ 1
  have hb : 0 ≤ b := ypos _
  have ht : b ≤ 1 := (band _ hy).1
  have hw : 0 ≤ W := extra_pos v hx
  have h1 : V ≤ 1 := by
    unfold V
    cases le_total (D.F x) (D.lean Q x) with
    | inl h => rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith only [(v.scan x hx).reverse]
    | inr h => rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith only [(v.scan _ hx).core]
  have h2 : U + 1/64*W ≤ 1 := (v.scan _ hx).side
  have h3 : U + V + 1/32*W ≤ 2 := by
    unfold U V W
    cases le_total (D.F x) (D.lean Q x) with
    | inl h => rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith only [(v.scan x hx).rimRev]
    | inr h => rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith only [(v.scan _ hx).mid]
  obtain ⟨hs,hs'⟩ := Rim.slope_bound y
  rcases hs' with h|h
  · have hu : U ≤ 1 := by linarith only [hw,h2]
    rw [h]
    linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht),
      mul_le_mul_of_nonneg_left h1 hb]
  have hm : b ≤ 1/2 := h
  have hr := add_le_add (mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1-2*b by linarith only [hm]))
    (mul_le_mul_of_nonneg_left h3 hb)
  refine (add_le_add_left (mul_le_mul_of_nonneg_right hs hw) _).trans ?_
  convert hr using 1 <;> ring



end Kasumi.Grid.Deep.Tide
#print axioms Kasumi.Grid.Deep.Tide.safe
