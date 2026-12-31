import GeneralHiddenMoments

/-! Every observed scalar is affine in stiffness at fixed shear. The
even part at stiffness one is affine in the squared shear rate. -/
noncomputable section
namespace Kasumi.General.Hidden
open Coupled Finset
open Kasumi.General.Shear

def Visible (U : ℝ) (J : Bulk.Field → ℝ) :=
  (∀ a, J (Shear.field 0 a U) + J (Shear.field 2 a U) =
        J (Shear.field 1 a U) + J (Shear.field 1 a U)) ∧
  PairedValue (fun a => J (Shear.field 1 a U))

variable (U : ℝ) (x : X)

theorem velocity_line (i : Axis) :
    Line (fun a => (Shear.field 1 a U).v x i) := by
  by_cases hi : i = 0
  · exact ⟨U, x 2, fun _ => by simp [Shear.field, hi]⟩
  · simpa [Shear.field, hi] using line_const 0

theorem deform_line (i j : Axis) :
    Line (fun a => (Shear.field 1 a U).F x i j) := by
  refine ⟨eye i j, x 0 * shearGrad i j, fun a => ?_⟩
  simp only [Shear.field, shearMap]
  ring

theorem mass_line (k : Slot) :
    Line (fun a => (Shear.field 1 a U).mass k x) := by
  cases k using Fin.cases with
  | zero => exact line_const (1 * 1)
  | succ i => simpa [Bulk.Field.mass, Shear.field] using velocity_line U x i

theorem mass_visible (k : Slot) : Visible U (fun b => b.mass k x) :=
  ⟨fun _ => rfl, (mass_line U x k).quad.paired⟩

theorem column_line (i : Axis) (k : Slot) :
    Line (fun a => (Shear.field 1 a U).column i k x) := by
  cases k using Fin.cases with
  | zero => exact line_const 0
  | succ j => simpa [Bulk.Field.column, Shear.field] using deform_line U x j i

theorem column_visible (i : Axis) (k : Slot) : Visible U (fun b => b.column i k x) :=
  ⟨fun _ => rfl, (column_line U x i k).quad.paired⟩

theorem evolution_visible (i j : Axis) (k : Slot) : Visible U (fun b => b.evolution i j k x) :=
  ⟨fun _ => rfl, (((mass_line U x k).mul (deform_line U x i j)).sub
    ((column_line U x j k).mul (velocity_line U x i))).paired⟩

theorem traction_mid (a : ℝ) (i : Axis) (k : Slot) :
    (Shear.field 0 a U).traction i k x + (Shear.field 2 a U).traction i k x =
    (Shear.field 1 a U).traction i k x + (Shear.field 1 a U).traction i k x := by
  cases k using Fin.cases with
  | zero => rfl
  | succ j =>
    simp only [Bulk.Field.traction, Fin.cases_succ, Shear.stress, mul_assoc, ← mul_sum]
    ring

theorem traction_quad (i : Axis) (k : Slot) :
    Quad (fun a => (Shear.field 1 a U).traction i k x) := by
  cases k using Fin.cases with
  | zero => exact (line_const 0).quad
  | succ j =>
    simp only [Bulk.Field.traction, Fin.cases_succ, Shear.stress, one_mul]
    have h : Line (fun a => (if i = j then (-1 : ℝ) else 0) +
        a * (shearGrad i j + shearGrad j i)) :=
      ⟨_, _, fun _ => rfl⟩
    exact h.quad.add (quad_sum (F := fun a l => shearMap (a * x 0) i l *
      shearMap (a * x 0) j l) fun l => (deform_line U x i l).mul (deform_line U x j l))

theorem momentum_quad (i : Axis) (k : Slot) :
    Quad (fun a => (Shear.field 1 a U).momentum i k x) :=
  ((mass_line U x k).mul (velocity_line U x i)).sub (traction_quad U x i k)

theorem momentum_visible (i : Axis) (k : Slot) : Visible U (fun b => b.momentum i k x) := by
  refine ⟨fun a => ?_, (momentum_quad U x i k).paired⟩
  simp only [Bulk.Field.momentum, sub_add_sub_comm, traction_mid U x a]
  rfl

theorem thermal_visible (k : Slot) : Visible U (fun b => b.thermal k x) := by
  refine ⟨fun _ => rfl, ?_⟩
  have he : Quad (fun a => (Shear.field 1 a U).e x) :=
    ⟨1, 0, x 0, fun _ => by simp [Shear.field]⟩
  simp only [Bulk.Field.thermal, mul_comm ((Shear.field _ _ _).mass _ _)]
  exact (he.product (mass_line U x k)).add (line_const (Fin.cases 0 (0 : Vec) k)).quad.paired

theorem stored_quad : Quad (fun a =>
    (Shear.field 1 a U).W ((Shear.field 1 a U).F x)) := by
  have h : Quad (fun a => contract ((Shear.field 1 a U).F x) ((Shear.field 1 a U).F x)) :=
    quad_sum (F := fun a i => ∑ j, ((Shear.field 1 a U).F x i j) *
      ((Shear.field 1 a U).F x i j)) fun i =>
      quad_sum (F := fun a j => ((Shear.field 1 a U).F x i j) *
        ((Shear.field 1 a U).F x i j)) fun j =>
        (deform_line U x i j).mul (deform_line U x i j)
  simpa only [Shear.field, mul_comm _ ((1 : ℝ) / 2)] using h.mul_const (1/2)

theorem kinetic_quad : Quad (fun a => (Shear.field 1 a U).kinetic x) := by
  have h := quad_sum (F := fun a i => ((Shear.field 1 a U).v x i)^2)
    (fun i => by simp only [sq]; exact (velocity_line U x i).mul (velocity_line U x i))
  simpa only [Bulk.Field.kinetic, div_eq_mul_inv] using h.mul_const 2⁻¹

theorem total_visible (k : Slot) : Visible U (fun b => b.total k x) := by
  refine ⟨fun a => ?_, ?_⟩
  · let flux (G : ℝ) (i : Axis) :=
      (Shear.field G a U).momentum i k x * (Shear.field G a U).v x i
    have hp : (∑ i, flux 0 i) + ∑ i, flux 2 i = (∑ i, flux 1 i) + ∑ i, flux 1 i := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have h := congrArg (fun y => y * (Shear.field 1 a U).v x i)
        ((momentum_visible U x i k).1 a)
      simp only [add_mul] at h
      exact h
    simp only [Bulk.Field.total]
    conv_lhs => rw [add_add_add_comm]
    conv_rhs => rw [add_add_add_comm]
    refine congrArg₂ (· + ·) ?_ hp
    simp only [Shear.field, Bulk.Field.mass, Bulk.Field.thermal, Bulk.Field.kinetic]
    ring
  · have h := paired_sum (F := fun a i =>
        (Shear.field 1 a U).momentum i k x * (Shear.field 1 a U).v x i)
      (fun i => (momentum_quad U x i k).product (velocity_line U x i))
    simp only [Bulk.Field.total, mul_comm ((Shear.field _ _ _).mass _ _)]
    exact ((thermal_visible U x k).2.add (((stored_quad U x).sub
      (kinetic_quad U x)).product (mass_line U x k))).add h

end Kasumi.General.Hidden
#print axioms Kasumi.General.Hidden.velocity_line
#print axioms Kasumi.General.Hidden.deform_line
#print axioms Kasumi.General.Hidden.mass_line
#print axioms Kasumi.General.Hidden.mass_visible
#print axioms Kasumi.General.Hidden.column_line
#print axioms Kasumi.General.Hidden.column_visible
#print axioms Kasumi.General.Hidden.evolution_visible
#print axioms Kasumi.General.Hidden.traction_mid
#print axioms Kasumi.General.Hidden.traction_quad
#print axioms Kasumi.General.Hidden.momentum_quad
#print axioms Kasumi.General.Hidden.momentum_visible
#print axioms Kasumi.General.Hidden.thermal_visible
#print axioms Kasumi.General.Hidden.stored_quad
#print axioms Kasumi.General.Hidden.kinetic_quad
#print axioms Kasumi.General.Hidden.total_visible
