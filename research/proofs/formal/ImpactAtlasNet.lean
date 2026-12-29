import ImpactAtlasTrim

/-! Gauss law on finite moving intersections. Each term of net is an integral of the actual inward trace against the outward conormal. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Control
open Coupled MeasureTheory Set Filter
open scoped Topology

variable {α : Type} {C : α → Current} {p : Patch α}

def outgoing (w : Wall) (ws : List Wall) (p : Patch α) (C : α → Current)
    (φ : Scalar) : ℝ :=
  -w.s * area w.g (inside w ws p C) φ

def net (p : Patch α) (C : α → Current) : List Wall → Source
  | [] => fun _ => 0
  | w::ws => fun φ => outgoing w ws p C φ + net p C ws ((site w).indicator φ)

def withinSource (ws : List Wall) (p : Patch α) (C : α → Current) (S : Source) : Source :=
  fun φ => S ((cell ws).indicator φ) - net p C ws φ

theorem restrict_twice (A B : Set X) (φ : Scalar) :
    A.indicator (B.indicator φ) = (B ∩ A).indicator φ := by
  funext x
  by_cases h : x ∈ A <;> by_cases k : x ∈ B <;> simp [h,k]

theorem cell_weak (h : Smooth p C) {S : Source} (hS : Weak (readout p C) S)
    (ws : List Wall) :
    Weak (trim (cell ws) (readout p C)) (withinSource ws p C S) := by
  induction ws with
  | nil =>
    have a : trim (cell []) (readout p C) = readout p C := by ext; simp [trim,cell]
    have b : withinSource [] p C S = S := by ext; simp [withinSource,cell,net]
    rwa [a,b]
  | cons w ws ih =>
    have a : trim (site w) (trim (cell ws) (readout p C)) =
        trim (cell (w::ws)) (readout p C) := by
      funext k
      simp only [trim,restrict_twice,cell,inter_comm (cell ws)]
    have b : cutSource w (withinSource ws p C S) (inside w ws p C) =
        withinSource (w::ws) p C S := by
      funext φ
      simp only [withinSource,cutSource,net,outgoing,cell,restrict_twice]
      ring
    rw [←a,←b]
    exact trim_weak w ih (inside_nice h w ws) (trace_inside h w ws)

theorem gauss (h : Smooth p C) (ws : List Wall) {φ : Scalar} (hp : Test φ) :
    net p C ws φ =
      account (density C) (jump C) p ((cell ws).indicator φ) +
      ∫ x, (cell ws).indicator (Wedge.work φ (readout p C)) x := by
  have e := (cell_weak h (global_weak h) ws).equation φ hp
  rw [work_trim,withinSource] at e
  linarith

end Kasumi.Impact.Atlas.Control
#print axioms Kasumi.Impact.Atlas.Control.restrict_twice
#print axioms Kasumi.Impact.Atlas.Control.cell_weak
#print axioms Kasumi.Impact.Atlas.Control.gauss
