import ImpactHullCheck

/-! A single unweighted energy survey. For a reading of 4 ± 1 the shock heat can approach 0 or 5 but neither is attainable. -/
noncomputable section
namespace Kasumi.Impact.Port.Hull.Demo
open Cone Set
open Atlas.Realization (Admissible Tail)
open Atlas.Cylinder hiding Pattern
open Design (Grid)


def grid : Grid := ⟨1,1,1,by decide,by decide⟩
def obs : Frame 1 := ⟨1,192,![⟨.scan 0,⟨0,0⟩⟩],![4],![1]⟩
def heat : Probe := ⟨.slot grid 0,⟨0,0⟩⟩
def room : QHeat := ![1,1,0,1,1]
def ends : Pin := ⟨![0,3,0,0,0],![5,0,0,0,0]⟩
def rate : Rate 1 := ⟨ends.left,ends.right,![0],![1]⟩

theorem check_obs : Ready obs := by decide +kernel
theorem check_room : Interior obs room := by decide +kernel
theorem check_rate : Full obs heat rate ends 0 5 (5/2) := by decide +kernel

theorem example_cost (s : Setting) (hs : Allowed s) (c R : ℝ) :
    Physical obs s (.slot grid 0) c R ↔ (5:ℝ)/2 + |c-5/2| ≤ R := by
  have he : Exact obs heat := by decide +kernel
  have ha := sharp_radius (c:=c) (R:=R) check_obs hs (interior_feasible check_obs check_room)
    check_rate.1 (exact_rows he).1 (exact_rows he).2
  have hl := check_rate.2.2.1
  have hr := check_rate.2.2.2.1
  rw [spread,midpoint,hl,hr] at ha
  norm_num at ha
  exact ha

end Kasumi.Impact.Port.Hull.Demo
#print axioms Kasumi.Impact.Port.Hull.Demo.check_obs
#print axioms Kasumi.Impact.Port.Hull.Demo.check_room
#print axioms Kasumi.Impact.Port.Hull.Demo.check_rate
#print axioms Kasumi.Impact.Port.Hull.Demo.example_cost
