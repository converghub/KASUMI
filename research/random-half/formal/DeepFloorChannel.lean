import DeepFloorTrains
import ExtraLowerData

noncomputable section
namespace Kasumi.Grid.Deep.Tide
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window Band


def liftY (y : ℕ) := Window.point Rim.Y 128 y
def gap (y : ℕ) := Window.primitive Rim.Y 128 y - 7/8*y

theorem band (y : ℕ) (hy : y ≤ 1024) : liftY y ≤ 1 ∧ |gap y| ≤ 791/16 := by
  have ht := Example.valid.scanY y hy
  rw [Layout.deviation, Example.valid.rim, Example.valid.eta] at ht
  change liftY y ≤ 1 ∧ |gap y| ≤ ((49437500000000:ℕ):ℝ)/((1000000000000:ℕ):ℝ) at ht
  norm_num at ht
  exact ht

theorem gap_last : gap 1024 = 0 := by
  have ht := Example.valid.finalY
  rw [Layout.deviation,Example.valid.rim,Example.valid.eta] at ht
  exact ht

theorem gap_zero : gap 0 = 0 := by
  have ht : Rim.Y 0 = 0 := by rfl
  simp [gap,primitive_zero ht]

theorem gap_step (y : ℕ) : gap (y+1)-gap y = liftY y - 7/8 := by
  unfold gap liftY
  push_cast
  linarith only [primitive_diff Rim.Y (w:=128) y]

theorem ypos (y : ℕ) : 0 ≤ liftY y := by
  rw [liftY,← Bridge.next]
  exact Bridge.blend_pos Rim.pos _

structure Plan where
  X : Bool → Train
  R : Bool → ℝ
  T : Bool → ℝ
  M : Bool → ℝ
  rawH : Bool → ℝ
  rawV : Bool → ℝ
  guide : Bool → Guide
  n : ℕ
  F : ℕ → ℝ
  z : ℝ

namespace Plan
variable (D : Plan)

def amp (x : ℕ) := ∑ j, (D.X j).edge (x+1)
def path (x : ℕ) := ∑ j, (D.X j).path x
def obs (A : Finset Place) (y x : ℕ) := liftY y * D.amp x * signs A (y,x)
def reports (A : Finset Place) := mirror (m:=512) (fun i => D.obs A i.1.val i.2.val)
def wall (x : ℕ) := 7*(D.z*D.path x-D.F x)
def weight (x : ℕ) := D.z*D.amp x-D.F (x+1)+D.F x

def lean (Q : Bool → ℝ) (x : ℕ) := ∑ j, (D.X j).edge x*Q j

def H (x : ℕ) := ∑ j, ((D.X j).edge x * D.R j +
  (D.X j).expense (D.guide j) (D.rawH j) D.n x)

def U (x : ℕ) := ∑ j, (D.X j).edge x * D.M j

def V (x : ℕ) := ∑ j, ((D.X j).edge (x+1) * D.T j + |(D.X j).change x| * D.M j)

structure Clear (Q : Bool → ℝ) (x : ℕ) : Prop where
  gain : ∀ j, 0 ≤ (D.X j).edge x
  small : D.amp x ≤ 1
  core : D.F x+D.H x ≤ 1
  wall : 0 ≤ D.wall x
  side : D.wall x + 1/64 * D.U x ≤ 1
  mid : D.wall x + (D.F x + D.H x) + 1/32 * D.U x ≤ 2
  reverse : 2*D.lean Q x - D.F x + D.H x ≤ 1
  rimRev : D.wall x + (2*D.lean Q x - D.F x + D.H x) + 1/32 * D.U x ≤ 2

structure Valid (Q : Bool → ℝ) : Prop where
  pos : 0 < D.z
  Mpos : ∀ j, 0 ≤ D.M j
  F0 : D.F 0 = 0
  scan : ∀ x ≤ 512, D.Clear Q x
  top : ∀ x < 512, 8*|D.weight x| * (791/16) + D.V x ≤ 1

theorem local_read : OneSign D.reports := by
  intro i
  refine ⟨((halfMap i).1.val,(halfMap i).2.val),fun A B he => ?_⟩
  simp only [reports,mirror,obs,signs,he]

theorem path_step (x : ℕ) : D.path (x+1)-D.path x = D.amp x := by
  simp only [path,amp,← sum_sub_distrib,Train.path_step]

theorem path_zero : D.path 0 = 0 :=
  sum_eq_zero fun j _ => ((D.X j).at_zero 0).2.1

end Plan

end Kasumi.Grid.Deep.Tide
#print axioms Kasumi.Grid.Deep.Tide.band
#print axioms Kasumi.Grid.Deep.Tide.Plan.local_read
