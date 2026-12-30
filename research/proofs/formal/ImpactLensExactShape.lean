import ImpactLensExactReadings
import ImpactCylinderRimFloor

/-! A geometry with two transverse cuts. The seam ramps occupy the two intervals of length h immediately adjacent to y = 1. The outer ramps are centred at a and b. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface


def low (h : ℝ) := 1-h/2
def high (h : ℝ) := 1+h/2

structure Shape where
  h : ℝ
  a : ℝ
  b : ℝ
  pos : 0 < h
  floor : 0 ≤ start h a
  left : finish h a ≤ start h (low h)
  right : finish h (high h) ≤ start h b
  roof : finish h b ≤ 2

variable (d : Shape)

def mask : Fin 5 → ℝ → ℝ :=
  ![fun _ => 0,fun _ => 1,
    fun y => 1-step d.h d.a y+(step d.h (high d.h) y-step d.h d.b y),
    fun y => step d.h d.a y-step d.h (low d.h) y+step d.h d.b y,
    fun y => 1-step d.h (low d.h) y]

theorem separation {h a b : ℝ} (hh : 0 < h) (hl : finish h a ≤ start h b) (y : ℝ) :
    step h b y ≤ step h a y := by
  rcases le_total y (start h b) with he|he
  · rw [before hh he]
    exact (ranged _ _ _).1
  rw [after hh (hl.trans he)]
  exact (ranged _ _ _).2

theorem left_end (h : ℝ) : finish h (low h) = 1 := by unfold finish low; ring
theorem right_end (h : ℝ) : start h (high h) = 1 := by unfold start high; ring

theorem ordered (y : ℝ) :
    step d.h d.b y ≤ step d.h (high d.h) y ∧
    step d.h (high d.h) y ≤ step d.h (low d.h) y ∧
    step d.h (low d.h) y ≤ step d.h d.a y :=
  ⟨separation d.pos d.right _,separation d.pos (by rw [left_end,right_end]) _,
    separation d.pos d.left _⟩

theorem bounded (i : Fin 5) (y : ℝ) : mask d i y ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h₁,h₂,h₃⟩ := ordered d y
  have hu := (ranged d.h d.a y).2
  have hl := (ranged d.h d.b y).1
  fin_cases i
  · exact ⟨le_rfl,zero_le_one⟩
  · exact ⟨zero_le_one,le_rfl⟩
  all_goals
    simp [mask]
    constructor <;> linarith only [h₁,h₂,h₃,hl,hu]

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.separation
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.left_end
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.right_end
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.ordered
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.bounded
