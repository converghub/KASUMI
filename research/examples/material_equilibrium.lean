import material_layer
import material_minimax

noncomputable section
namespace Kasumi.FreeBoundary.Material
open Coupled hiding elastic
open Set Filter
open scoped Topology

open MeasureTheory

def Branches (w : ℝ → ℝ) : Prop :=
  ∀ᵐ z : ℝ, z ≠ 0 ∧ ∃ s : ℝ, HasDerivAt w s z ∧
    (if z < 0 then s = 4 ∨ s = -4 else s = 0)

theorem reverse_branches {w : ℝ → ℝ} (hw : Branches w) : Branches (-w) := by
  unfold Branches at *
  filter_upwards [hw] with z hz
  obtain ⟨hne,s,hd,hs⟩ := hz
  refine ⟨hne,-s,hd.neg,?_⟩
  split at hs
  · rename_i h
    rw [if_pos h]
    rcases hs with rfl|rfl <;> norm_num
  · rename_i h
    rw [if_neg h,hs,neg_zero]

def choice (w : ℝ → ℝ) (z : ℝ) : Mat :=
  if z < 0 then
    if deriv w z = 4 then first (2/3) 1 (axial 6 1 4) else first (2/3) 1 (axial 6 1 (-4))
  else first 0 1 (liquidF (1/3))

theorem choice_measurable (w : ℝ → ℝ) (i j : Axis) : Measurable (fun z => choice w z i j) := by
  simp only [choice,ite_apply]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (Measurable.ite (measurableSet_eq_fun (measurable_deriv w) measurable_const)
      measurable_const measurable_const) measurable_const

theorem choice_bounded (w : ℝ → ℝ) : ∃ C, ∀ z i j, |choice w z i j| ≤ C := by
  let A := first (2/3) 1 (axial 6 1 4)
  let B := first (2/3) 1 (axial 6 1 (-4))
  let D := first 0 1 (liquidF (1/3))
  refine ⟨max (max ‖A‖ ‖B‖) ‖D‖,?_⟩
  intro z i j
  rw [← Real.norm_eq_abs]
  refine (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans ?_)
  unfold choice
  split
  · split
    · exact (le_max_left _ ‖B‖).trans (le_max_left _ _)
    · exact (le_max_right ‖A‖ _).trans (le_max_left _ _)
  · exact le_max_right _ _

theorem choice_normal (w : ℝ → ℝ) (z : ℝ) (i : Axis) : choice w z i 2 = loadVec i := by
  unfold choice
  split
  · split
    · exact congrFun ((prescribed_iff 4).mpr (by norm_num)) i
    · exact congrFun ((prescribed_iff (-4)).mpr (by norm_num)) i
  · exact congrFun liquid_values.1 i

def Observed (w : ℝ → ℝ) (X : Vec) : Prop :=
  let z := X 2
  let F := grad w X
  jac F = (if z < 0 then 6 else 2) ∧
  cauchy (rigidity z) 1 F = (if z < 0 then solidTensor else fluidTensor) ∧
  old (rigidity z) 1 F = (if z < 0 then 431/2 else 1/2) ∧
  (z < 0 → (F 1 2)^2 = 16)

theorem layer_data {w : ℝ → ℝ} (hw : Branches w) :
    ∀ᵐ X : Vec, piolaField w X = choice w (X 2) ∧ Observed w X := by
  unfold Branches at hw
  filter_upwards [lift_ae hw] with X hx
  obtain ⟨hne,s,hd,hs⟩ := hx
  have hg : grad w X = slabF (X 2) s := funext fun i => funext (place_gradient hne hd i)
  unfold piolaField Observed
  dsimp only
  rw [hg,choice,hd.deriv]
  by_cases hz : X 2 < 0
  · rw [if_pos hz] at hs
    have he : s^2 = 16 := by rcases hs with rfl|rfl <;> norm_num
    simp only [rigidity,slabF,if_pos hz,axial_jac,slab_stress he,slab_energy,he]
    have hi (r : ℝ) : axial 6 1 r 1 2 = r := rfl
    rcases hs with rfl|rfl <;> norm_num [hi]
  · rw [if_neg hz] at hs
    simp only [slabF,rigidity,if_neg hz,hs]
    change _ = _ ∧ jac (liquidF (1/3)) = 2 ∧ cauchy 0 1 (liquidF (1/3)) = _ ∧
      old 0 1 (liquidF (1/3)) = _ ∧ _
    exact ⟨rfl,by norm_num [slab_jac],liquid_values.2.1,liquid_values.2.2,fun h => (hz h).elim⟩

theorem layer_balance {w : ℝ → ℝ} (hw : Branches w) : Weak (piolaField w) :=
  weak_layers (choice_measurable w) (choice_bounded w) (choice_normal w)
    ((layer_data hw).mono fun _ h => h.1)

end Kasumi.FreeBoundary.Material
end
#print axioms Kasumi.FreeBoundary.Material.reverse_branches
#print axioms Kasumi.FreeBoundary.Material.choice_measurable
#print axioms Kasumi.FreeBoundary.Material.choice_bounded
#print axioms Kasumi.FreeBoundary.Material.choice_normal
#print axioms Kasumi.FreeBoundary.Material.layer_data
#print axioms Kasumi.FreeBoundary.Material.layer_balance
