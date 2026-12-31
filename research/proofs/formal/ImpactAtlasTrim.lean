import ImpactAtlasWall

/-! Cutting a weak current creates an oriented, interior trace on each newly exposed portion of a wall. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Control
open Coupled MeasureTheory Set Filter
open scoped Topology

def trim (A : Set X) (C : Current) : Current := fun k => A.indicator (C k)

def cutSource (w : Wall) (S : Source) (T : Vec → ℝ) : Source :=
  fun φ => S ((site w).indicator φ) + w.s * area w.g T φ

theorem work_trim (A : Set X) (C : Current) (φ : Scalar) :
    Wedge.work φ (trim A C) = A.indicator (Wedge.work φ C) := by
  ext x
  by_cases hx : x ∈ A <;> simp [Wedge.work,trim,hx]

theorem trim_weak {S : Source} {T : Vec → ℝ} {C : Current} (w : Wall)
    (hw : Weak C S) (hn : Nice T) (ht : Trace w.g w.s (Wedge.work (level w.g) C) T) :
    Weak (trim (site w) C) (cutSource w S T) := by
  have ho := (side_open w.g w.s).measurableSet
  refine ⟨fun i => (hw.coeff i).restrict ho,?_,?_⟩
  · intro g s φ hp hc
    exact (clip_source hw.source ho g s φ hp hc).add
      (tendsto_const_nhds.mul (area_stable w.g hn g s φ hp hc))
  intro φ hp
  rw [work_trim,cutSource]
  rw [add_comm (S _),←add_assoc]
  exact restricted w.g w.s C w.sign hw ht hp

variable {α : Type} {C : α → Current} {p : Patch α}

def inside (w : Wall) (ws : List Wall) (p : Patch α) (C : α → Current) :=
  (visible w ws).indicator (actual C w.g w.s p)

theorem trace_inside (h : Smooth p C) (w : Wall) (ws : List Wall) :
    Trace w.g w.s (Wedge.work (level w.g) (trim (cell ws) (readout p C)))
      (inside w ws p C) := by
  rw [work_trim]
  filter_upwards [trace_actual h w.g w.s w.sign,enters_all w ws] with y hy hv
  by_cases he : y ∈ visible w ws
  · rw [inside,indicator_of_mem he]
    exact hy.congr' (hv.mono (fun _ ht => (indicator_of_mem (ht.mpr he) _).symm))
  rw [inside,indicator_of_not_mem he]
  exact tendsto_const_nhds.congr' (hv.mono
    (fun _ ht => (indicator_of_not_mem (mt ht.mp he) _).symm))

theorem inside_nice (h : Smooth p C) (w : Wall) (ws : List Wall) :
    Nice (inside w ws p C) :=
  (trace_nice h w.g w.s).restrict (visible_meas w ws)

end Kasumi.Impact.Atlas.Control
#print axioms Kasumi.Impact.Atlas.Control.work_trim
#print axioms Kasumi.Impact.Atlas.Control.trim_weak
#print axioms Kasumi.Impact.Atlas.Control.trace_inside
#print axioms Kasumi.Impact.Atlas.Control.inside_nice
