import material_equilibrium

noncomputable section
namespace Kasumi.FreeBoundary.Material
open Coupled hiding elastic
open Set Filter
open scoped Topology

open MeasureTheory

theorem shear_entry {w : ℝ → ℝ} {X : Vec} {s : ℝ} (hz : X 2 < 0)
    (hd : HasDerivAt w s (X 2)) : grad w X 1 2 = s := by
  rw [grad,place_gradient hz.ne hd,slabF,if_pos hz]
  rfl

/-- The two static placements are continuous bijections on all of label
space. Both have the same stress, energy and volume data off the folds. -/
def Equilibrium (w : ℝ → ℝ) : Prop :=
  Continuous (place w) ∧ Function.Bijective (place w) ∧ Weak (piolaField w) ∧
    ∀ᵐ X : Vec, Observed w X

theorem equilibrium {w : ℝ → ℝ} (hc : Continuous w) (hs : Branches w) :
    Equilibrium w :=
  ⟨place_continuous hc,place_bijective w,layer_balance hs,(layer_data hs).mono fun _ h => h.2⟩

theorem same_grid {h : ℝ} (hh : 0 < h) {X : Vec}
    (hx : 0 ≤ X 2 ∨ ∃ m : ℤ, X 2 = m*h) :
    place (tent h) X = place (-tent h) X := by
  have ht : tent h (X 2) = 0 := by
    rcases hx with ha | ⟨m,hm⟩
    · exact tent_flat h ha
    · rw [hm,tent_grid hh]
  simp only [place,Pi.neg_apply,ht,neg_zero]

theorem gradient_cost {h : ℝ} (hh : 0 < h) :
    ∀ᵐ X : Vec, X 2 < 0 →
      let f := fun q : ℝ => max |q - grad (tent h) X 1 2| |q - grad (-tent h) X 1 2|
      f 0 = 4 ∧ ∀ q, 4 ≤ f q := by
  filter_upwards [lift_ae (tent_slopes hh)] with X hx
  rintro hz
  obtain ⟨_,s,hd,hs⟩ := hx
  rw [if_pos hz] at hs
  dsimp only
  have hneg : HasDerivAt (-tent h) (-s) (X 2) := hd.neg
  rw [shear_entry hz hd,shear_entry hz hneg]
  rcases hs with rfl | rfl
  · exact gradient_minimax
  · simp only [neg_neg]
    exact ⟨by rw [max_comm]; exact gradient_minimax.1,fun q => by
      rw [max_comm]; exact gradient_minimax.2 q⟩

theorem hidden {h : ℝ} (hh : 0 < h) :
    Equilibrium (tent h) ∧ Equilibrium (-tent h) ∧
    (∀ X : Vec, (0 ≤ X 2 ∨ ∃ m : ℤ, X 2 = m*h) → place (tent h) X = place (-tent h) X) ∧
    (∀ z, |tent h z| ≤ 2*h ∧ |-(tent h z)| ≤ 2*h) ∧
    ∀ est : ℝ → ℝ, ∃ z ∈ Icc (-h) 0,
      2*h ≤ max |est z - tent h z| |est z - -(tent h z)| :=
  ⟨equilibrium (tent_continuous h) (tent_slopes hh),
    equilibrium (tent_continuous h).neg (reverse_branches (tent_slopes hh)),
    fun _ => same_grid hh, minimax hh⟩

theorem readout {d η : ℝ} (hd : 0 < d) (hη : 0 ≤ η) :
    (¬ ∃ y : ℝ, |y - first (2/3) 1 (axial 6 1 (4+d)) 2 2| ≤ η ∧
      |y - first (2/3) 1 (axial 6 1 (-4+d)) 2 2| ≤ η) ↔ η < 64*d/9 := by
  have h (s : ℝ) : first (2/3) 1 (axial 6 1 s) 2 2 = normal s := congrFun (axial_balance s) 2
  simp only [h]
  exact probe_iff hd hη

end Kasumi.FreeBoundary.Material
end
#print axioms Kasumi.FreeBoundary.Material.shear_entry
#print axioms Kasumi.FreeBoundary.Material.equilibrium
#print axioms Kasumi.FreeBoundary.Material.same_grid
#print axioms Kasumi.FreeBoundary.Material.gradient_cost
#print axioms Kasumi.FreeBoundary.Material.hidden
#print axioms Kasumi.FreeBoundary.Material.readout
