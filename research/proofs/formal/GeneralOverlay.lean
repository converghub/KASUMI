import GeneralHeat
import GeneralHiddenCaloric

/-! Adjoin passive shear constituents to any background solution.
Their fields cross every background cut without a jump. -/
noncomputable section
namespace Kasumi.General
open Coupled MeasureTheory Finset

variable {C E I : Type*} [MeasurableSpace E] (p : Flow C E I) (b c U : ℝ)

def Flow.overlay : Flow C E (I ⊕ Hidden.I) where
  geo := p.geo
  field a := Sum.elim (p.field a) (Hidden.mix b c U)
  phase a := Sum.elim (p.phase a) (fun i => if Hidden.solid i then .solid else .liquid)
  transfer a x := Sum.elim (fun i => Sum.elim (p.transfer a x i) (fun _ => 0)) (fun _ _ => 0)
  input a x := Sum.elim (p.input a x) (fun _ => 0)
  entropy a := Sum.elim (p.entropy a) (fun i => Hidden.entropy (Hidden.mix b c U i))
  mode s := Sum.elim (p.mode s) (fun _ => .through)

variable [Fintype I]
theorem overlay_left (a : C) (x : X) (i : I) :
    (p.overlay b c U).atPoint a x (.inl i) = p.atPoint a x i := by
  simp [Flow.atPoint, Flow.overlay, actionAt, Fintype.sum_sum_type]
  funext j
  simp [actionAt, Fintype.sum_sum_type]

theorem overlay_right (a : C) (x : X) (i : Hidden.I) :
    (p.overlay b c U).atPoint a x (.inr i) = Hidden.trial b c U x i := by
  simp [Flow.atPoint, Flow.overlay, actionAt, Fintype.sum_sum_type, Hidden.trial, Pi.zero_def]
  funext j
  simp [actionAt, Fintype.sum_sum_type]

theorem overlay_interior (a : C) (x : X) (h : Interior p a x) :
    Interior (p.overlay b c U) a x := by
  constructor
  · rintro (i|i)
    · rw [overlay_left]
      exact h.laws i
    · rw [overlay_right]
      exact Hidden.mix_laws _ _ _ _ _
  · rintro (i|i)
    · rw [overlay_left]
      exact h.viscosity i
    · rw [overlay_right, Hidden.mix_viscous]
      exact sq_nonneg _
  · rintro (i|i) (j|j) k
    · exact h.reaction i j k
    all_goals simp [Flow.overlay]
  · rintro (i|i) (j|j)
    · simp only [workAt, overlay_left]
      exact h.dissipate i j
    all_goals simp [workAt, Flow.overlay]
  · simp [Flow.overlay, Fintype.sum_sum_type, h.energy]

omit [Fintype I] in
theorem overlay_regular (h : RegularCurrents p) :
    RegularCurrents (p.overlay b c U) := by
  constructor
  · rintro (i|i)
    · exact h.mass i
    · exact fun _ k => Shear.mass_c1 _ _ _ k
  · rintro (i|i) j
    · exact h.momentum i j
    · exact fun _ k => Shear.momentum_c1 _ _ _ j k
  · rintro (i|i)
    · exact h.energy i
    · exact fun _ k => Shear.total_c1 _ _ _ k
  · rintro (i|i)
    · exact h.thermal i
    · exact fun _ k => Shear.thermal_c1 _ _ _ k
  · rintro (i|i) j
    · exact h.piola i j
    · exact fun _ k => Shear.column_c1 _ _ _ j k
  · rintro (i|i) j l
    · exact h.evolution i j l
    · exact fun _ k => Shear.evolution_c1 _ _ _ j l k

theorem overlay_solution [Fintype C] [Nonempty I] (h : Solution p) :
    Solution (p.overlay b c U) := by
  refine ⟨h.geometry, h.cover, overlay_regular p b c U h.regular, ?_, ?_⟩
  · intro a
    filter_upwards [h.interior a] with x hx using overlay_interior p b c U a x hx
  · filter_upwards [h.transmission] with s hs
    rintro (i|i)
    · exact hs i
    · exact ⟨one_pos, one_pos, (hs (Classical.arbitrary I)).unit, rfl⟩

theorem overlay_visc (a : C) (x : X) (k : Bool) :
    (p.overlay b c U).visc k a x =
      p.visc k a x + loss (Hidden.trial b c U x) Hidden.solid k := by
  have t (j : Hidden.I) : (p.overlay b c U).solid a (.inr j) = Hidden.solid j := by
    cases hh : Hidden.solid j <;> simp [Flow.solid, Flow.overlay, hh]
  simp only [Flow.visc, loss, Fintype.sum_sum_type, t, overlay_left, overlay_right]
  rfl

theorem overlay_drag (a : C) (x : X) :
    (p.overlay b c U).drag a x = p.drag a x := by
  simp only [Flow.drag, dragAt, Fintype.sum_sum_type, workAt, overlay_left, overlay_right]
  simp [Flow.overlay]

theorem overlay_compression (a : C) (x : X) :
    (p.overlay b c U).compression a x = p.compression a x := by
  simp [Flow.compression, Fintype.sum_sum_type, overlay_left, overlay_right,
    Hidden.mix_compression]

theorem overlay_sheets :
    (p.overlay b c U).press = p.press ∧ (p.overlay b c U).shock = p.shock ∧
    (p.overlay b c U).slip = p.slip := by
  refine ⟨funext fun s => ?_, funext fun s => ?_, funext fun s => ?_⟩ <;>
    simp [Flow.press, Flow.shock, Flow.slip, Fintype.sum_sum_type, Flow.face,
      Flow.overlay, Face.Pair.compression, Face.Pair.shock, Face.Pair.slip]

end Kasumi.General
#print axioms Kasumi.General.overlay_left
#print axioms Kasumi.General.overlay_right
#print axioms Kasumi.General.overlay_interior
#print axioms Kasumi.General.overlay_regular
#print axioms Kasumi.General.overlay_solution
#print axioms Kasumi.General.overlay_visc
#print axioms Kasumi.General.overlay_drag
#print axioms Kasumi.General.overlay_compression
#print axioms Kasumi.General.overlay_sheets
