import PressureWorkSegment

/-! An affine majorant and a certified pointwise shortfall are sufficient for a one-dimensional search. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical

structure Cut where
  height : ℝ
  rate : ℝ
  defect : ℝ

def line (a : Cut) (b y : ℝ) := a.height+(y-b)*a.rate
def floorAt (o : ℝ → Cut) (b : ℝ) := (o b).height-(o b).defect
def Domain := Set.Icc (0:ℝ) 1

structure Envelope (F : ℝ → ℝ) (o : ℝ → Cut) : Prop where
  lower : ∀ b ∈ Domain, floorAt o b ≤ F b
  upper : ∀ b ∈ Domain, ∀ y ∈ Domain, F y ≤ line (o b) b y

structure Search where
  left : ℝ
  right : ℝ
  candidate : ℝ
  slack : ℝ

def SearchStart : Search := ⟨0,1,0,0⟩
def center (s : Search) := (s.left+s.right)/2
def track (o : ℝ → Cut) (s : Search) :=
  if floorAt o s.candidate < floorAt o (center s) then center s else s.candidate
def refineSearch (o : ℝ → Cut) (s : Search) : Search :=
  let b := center s
  let a := o b
  let best := track o s
  let slack := max s.slack a.defect
  if 0 ≤ a.rate then ⟨b,s.right,best,slack⟩ else ⟨s.left,b,best,slack⟩
def sequence (o : ℝ → Cut) : ℕ → Search
  | 0 => SearchStart
  | n+1 => refineSearch o (sequence o n)

structure Guarded (F : ℝ → ℝ) (o : ℝ → Cut) (s : Search) : Prop where
  start : 0 ≤ s.left
  order : s.left ≤ s.right
  finish : s.right ≤ 1
  trial : s.candidate ∈ Domain
  safe : ∀ y ∈ Domain, y ∉ Set.Icc s.left s.right → F y ≤ floorAt o s.candidate+s.slack

variable {F : ℝ → ℝ} {o : ℝ → Cut} {s : Search} (ok : Guarded F o s)

theorem initial_guard (F : ℝ → ℝ) (o : ℝ → Cut) :
    Guarded F o SearchStart :=
  ⟨le_rfl,zero_le_one,le_rfl,⟨le_rfl,zero_le_one⟩,fun _ h hn => False.elim (hn h)⟩

include ok
theorem halves : s.left ≤ center s ∧ center s ≤ s.right := by
  rw [center]
  constructor <;> linarith only [ok.order]

theorem center_inside : center s ∈ Domain :=
  ⟨ok.start.trans (halves ok).1,(halves ok).2.trans ok.finish⟩

theorem track_choice :
    track o s ∈ Domain ∧ floorAt o (track o s) = max (floorAt o s.candidate) (floorAt o (center s)) := by
  rw [track]
  split_ifs with h
  · exact ⟨center_inside ok,(max_eq_right h.le).symm⟩
  exact ⟨ok.trial,(max_eq_left (le_of_not_gt h)).symm⟩

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.initial_guard
#print axioms Kasumi.PressureWork.halves
#print axioms Kasumi.PressureWork.center_inside
#print axioms Kasumi.PressureWork.track_choice
