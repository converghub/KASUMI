import CaseForceCubePair
import CaseForceCubeForce
import CaseForcePolish
import CaseForceFaceError
import CaseForcePinch

/-! Nearest rounding on one shared face. Every strictly convex permutation
symmetric residual score decreases. The weighted distance to the ideal
correction decreases too. The frozen x-force error flips and grows. -/
noncomputable section
namespace Kasumi.CaseForce.Cube
open Kasumi.PressureWork Kasumi.WallLedger

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem polished_same : exact cube admissible = exact polished admissible := by
  have hp := primal cube admissible graph_ok
  have hq := primal polished admissible (accept_flows polished polished_ok dual_ok)
  rw [pred_rule cube admissible] at hp
  rw [pred_rule polished admissible] at hq
  rw [exact,exact,pred_rule cube admissible,pred_rule polished admissible]
  exact same_target (model cube admissible) (vec cube.u) _ _ _ _ _ hp hq

theorem midpoint_gap :
    (pick rows 20 114:ℝ) + pick rows 28 114 < 2 * exact cube admissible 114 := by
  have hp : 0 < (excess:ℝ) := by exact_mod_cast excess_ok.1
  have hz := excess_ok.2
  rw [total_eq] at hz
  have hz' : 4 * (polished.w 114:ℝ) * (gram polished.h polished.h:ℝ) < (excess:ℝ)^2 := by
    exact_mod_cast hz
  have bound := coordinate_sq polished admissible 114
  rw [polished_same]
  by_contra! hn
  have he : (excess:ℝ) = 2 * (pred polished 114:ℝ) -
      ((pick rows 20 114:ℝ) + pick rows 28 114) := by
    rw [excess,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_ofNat]
  have step : (excess:ℝ) ≤ 2 * ((pred polished 114:ℝ) - exact polished admissible 114) := by
    linarith only [he,hn]
  have hs := pow_le_pow_left₀ hp.le step 2
  rw [mul_pow,← neg_sub (exact polished admissible 114),neg_sq] at hs
  linarith only [hz',hs,bound]

def ideal (i : Edge) := exact cube admissible i / (scale:ℝ)
def loss (u : Vec Edge) := sqN (R (model cube admissible)) (u-ideal)

theorem better_flux : loss (field 28) < loss (field 20) := by
  refine closer_single _ _ _ _ (R_pos _) 114 (fun e he => (pair_field.2 e he).symm) ?_ ?_
  · rw [pair_field.1]
    exact lt_add_of_pos_right _ (by positivity)
  · change (pick rows 20 114:ℝ) / scale + (pick rows 28 114:ℝ) / scale <
      2 * (exact cube admissible 114 / scale)
    rw [←add_div,←mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right scale_pos).mpr midpoint_gap

theorem contraction :
    Pinch 69 111 (residual (field 20)) (residual (field 28)) := by
  obtain ⟨a,b,c,d,e,f⟩ := pair_cells
  exact ⟨a,b,c,d,e,f⟩

theorem comparison :
    Rounded (field 20) ∧ Rounded (field 28) ∧
    loss (field 28) < loss (field 20) ∧
    (∀ F : (Fin 116 → ℝ) → ℝ, ConvexOn ℝ Set.univ F →
      (∀ σ : Equiv.Perm (Fin 116), ∀ x, F (x ∘ σ) = F x) →
      F (residual (field 28)) ≤ F (residual (field 20))) ∧
    (∀ p : ℝ, 1 < p → ∑ t, |residual (field 28) t| ^ p <
      ∑ t, |residual (field 20) t| ^ p) ∧
    (∑ t, |residual (field 28) t|) = ∑ t, |residual (field 20) t| ∧
    drag (field 20) < 0 ∧ 0 < drag (field 28) ∧
    10 * |drag (field 20)| < |drag (field 28)| :=
  ⟨fields_nearest _, fields_nearest _, better_flux,
   fun _ hc hs => contraction.decreases hc (hs _ _),
   contraction.strict_powers, contraction.one_equal, pair_drag⟩

def reading (a b : ℝ) (u : Vec Edge) := a * drag u + b * side u

theorem all_ratios {k : ℝ} (hk : 0 < k) :
    ∃ a b : ℝ, a^2+b^2 = 1 ∧ reading a b (field 20) < 0 ∧
      0 < reading a b (field 28) ∧ |reading a b (field 28)| = k * |reading a b (field 20)| :=
  direction pair_independent hk

end Kasumi.CaseForce.Cube
#print axioms Kasumi.CaseForce.Cube.polished_same
#print axioms Kasumi.CaseForce.Cube.midpoint_gap
#print axioms Kasumi.CaseForce.Cube.better_flux
#print axioms Kasumi.CaseForce.Cube.contraction
#print axioms Kasumi.CaseForce.Cube.comparison
#print axioms Kasumi.CaseForce.Cube.all_ratios
