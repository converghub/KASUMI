import ExtraLowerBridge
import LargeLowerReflect

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window Band


abbrev Tile := Label 128 64

structure Design where
  L : Layout Bool 512 128 64
  R : Bool → ℝ
  T : Bool → ℝ
  M : Bool → ℝ
  F : ℕ → ℝ

namespace Design
variable (D : Design)

def wall (x : ℕ) := 7*(D.L.z*D.L.path x - D.F x)

def weight (x : ℕ) := D.L.z*D.L.amp x - D.F (x+1) + D.F x

def chargeH (x : ℕ) := ∑ j, (Bridge.blend (D.L.X j) 64 x * D.R j +
  |Bridge.diff (D.L.X j) 64 x| * (D.L.guide j).budget (D.L.R j) 64 (x%64) D.L.n)

def extra (x : ℕ) := ∑ j, Bridge.blend (D.L.X j) 64 x * D.M j

def chargeV (x : ℕ) := ∑ j, (Window.point (D.L.X j) 64 x * D.T j +
  |Bridge.diff (D.L.X j) 64 x| * D.M j)

structure Clear (x : ℕ) : Prop where
  small : D.L.amp x ≤ 1
  core : D.F x + D.chargeH x ≤ 1
  wall : 0 ≤ D.wall x
  side : D.wall x + 1/64 * D.extra x ≤ 1
  mid : D.wall x + (D.F x+D.chargeH x) + 1/32 * D.extra x ≤ 2
  top : 8*|D.weight x| * D.L.G + D.chargeV x ≤ 1

structure Valid : Prop where
  ypos : 0 < D.L.z
  rim : D.L.Y = Rim.Y
  eta : D.L.η = 7/8
  X0 : ∀ j, D.L.X j 0 = 0
  X8 : ∀ j, D.L.X j 8 = 0
  Xn : ∀ j i, 0 ≤ D.L.X j i
  Mpos : ∀ j, 0 ≤ D.M j
  F0 : D.F 0 = 0
  Fn : ∀ x, 0 ≤ D.F x
  finalY : D.L.deviation 1024 = 0
  scanY : ∀ y ≤ 1024, Window.point D.L.Y 128 y ≤ 1 ∧ |D.L.deviation y| ≤ D.L.G
  scanX : ∀ x ≤ 512, D.Clear x

variable {D} (v : D.Valid)
include v

theorem ypos (y : ℕ) : 0 ≤ Window.point D.L.Y 128 y := by
  rw [v.rim,← Bridge.next]
  exact Bridge.blend_pos Rim.pos _

theorem amp_pos (x : ℕ) : 0 ≤ D.L.amp x := by
  exact sum_nonneg fun j _ => by rw [← Bridge.next]; exact Bridge.blend_pos (v.Xn j) _

theorem extra_pos (x : ℕ) : 0 ≤ D.extra x :=
  sum_nonneg fun j _ => mul_nonneg (Bridge.blend_pos (v.Xn j) _) (v.Mpos j)

theorem safe {y x : ℕ} (hy : y ≤ 1024) (hx : x ≤ 512) :
    (1-Window.point D.L.Y 128 y)*D.wall x + Window.point D.L.Y 128 y*(D.F x+D.chargeH x) +
      Rim.slope y * D.extra x ≤ 1 := by
  let b := Window.point D.L.Y 128 y
  let U := D.wall x
  let V := D.F x + D.chargeH x
  let W := D.extra x
  change (1-b)*U + b*V + Rim.slope y*W ≤ 1
  have hb : 0 ≤ b := ypos v _
  have ht : b ≤ 1 := (v.scanY _ hy).1
  have hw : 0 ≤ W := extra_pos v _
  have h1 : V ≤ 1 := (v.scanX _ hx).core
  have h2 : U + 1/64*W ≤ 1 := (v.scanX _ hx).side
  have h3 : U + V + 1/32*W ≤ 2 := (v.scanX _ hx).mid
  obtain ⟨hs,hs'⟩ := Rim.slope_bound y
  rcases hs' with h|h
  · have hu : U ≤ 1 := by linarith only [hw,h2]
    rw [h]
    linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht),
      mul_le_mul_of_nonneg_left h1 hb]
  have hm : b ≤ 1/2 := by unfold b; rw [v.rim]; exact h
  have hr := add_le_add (mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1-2*b by linarith only [hm]))
    (mul_le_mul_of_nonneg_left h3 hb)
  refine (add_le_add_left (mul_le_mul_of_nonneg_right hs hw) _).trans ?_
  convert hr using 1 <;> ring

end Design

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Design.safe
