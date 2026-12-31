import GeneralBulk

/-! Co-located constituents interact through any dissipative action-reaction
law. Its force may depend nonlinearly on the surrounding state. -/
noncomputable section
namespace Kasumi.General
open Coupled Finset

variable {I : Type*} [Fintype I]
def actionAt (R : I → I → Vec) (i : I) : Vec := fun j => ∑ l, R i l j

def workAt (R : I → I → Vec) (v : I → Vec) (i l : I) : ℝ :=
  ∑ j, (v l j - v i j) * R i l j

def dragAt (R : I → I → Vec) (v : I → Vec) : ℝ :=
  (∑ i, ∑ l, workAt R v i l) / 2

def Paired (R : I → I → Vec) : Prop := ∀ i l j, R i l j = -R l i j

variable {R : I → I → Vec}

theorem cancel_pairs (h : Paired R) (j : Axis) : ∑ i, actionAt R i j = 0 := by
  have hz : (∑ i, ∑ l, R i l j) = -(∑ i, ∑ l, R i l j) := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => h _ _ _
  unfold actionAt
  linarith only [hz]

theorem drag_formula (h : Paired R) (v : I → Vec) :
    dragAt R v = -(∑ i, Bulk.dot (v i) (actionAt R i)) := by
  have a : (∑ i, ∑ l, ∑ j, v l j * R i l j) =
      -(∑ i, ∑ l, ∑ j, v i j * R i l j) := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
    rw [h l i, mul_neg]
  have b (i : I) : Bulk.dot (v i) (actionAt R i) = ∑ l, ∑ j, v i j * R i l j := by
    simp only [Bulk.dot, actionAt, mul_sum]
    rw [sum_comm]
  simp only [dragAt, workAt, sub_mul, sum_sub_distrib, b, a]
  ring

theorem dragAt_nonneg {v : I → Vec} (h : ∀ i l, 0 ≤ workAt R v i l) :
    0 ≤ dragAt R v :=
  div_nonneg (sum_nonneg fun i _ => sum_nonneg fun l _ => h i l) zero_le_two

def loss (p : I → Bulk.Point) (solid : I → Bool) (b : Bool) :=
  ∑ i, if solid i = b then (p i).viscous else 0

theorem loss_nonneg {p : I → Bulk.Point} (h : ∀ i, 0 ≤ (p i).viscous)
    (solid : I → Bool) (b : Bool) : 0 ≤ loss p solid b := by
  refine sum_nonneg fun i _ => ?_
  split
  · exact h i
  · exact le_rfl

theorem local_heat (p : I → Bulk.Point) (solid : I → Bool)
    (hp : ∀ i, (p i).Laws) (ha : Paired R)
    (hf : ∀ i, (p i).force = actionAt R i)
    (he : ∑ i, (p i).energyInput = 0) :
    ∑ i, (p i).thermalRate =
    (∑ i, (p i).compression) + dragAt R (fun i => (p i).velocity) +
      loss p solid false + loss p solid true := by
  have hv : ∑ i, (p i).viscous = loss p solid false + loss p solid true := by
    rw [loss, loss, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases solid i <;> simp
  simp only [Bulk.Point.heat (hp _), hf, sum_sub_distrib, sum_add_distrib, he, hv,
    drag_formula ha]
  ring

end Kasumi.General
#print axioms Kasumi.General.cancel_pairs
#print axioms Kasumi.General.drag_formula
#print axioms Kasumi.General.dragAt_nonneg
#print axioms Kasumi.General.loss_nonneg
#print axioms Kasumi.General.local_heat
