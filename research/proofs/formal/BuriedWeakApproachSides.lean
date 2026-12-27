import BuriedWeakApproach

noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

open Filter Topology
variable (P : Setup) (T : Train a) (ξ : ℝ) (k : Index T)
    (c r : ℝ) (d : Wall) (t : ℝ) (u : Cross)

variable (hr : r^2=1) (ht : t ∈ times a)
include hr ht
theorem shock_sides :
    HasTraces P T ξ k r (shock a (T.points.get k)) t u (middle (ok T k) P.α)
      (inlet (ok T k) P.α r) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ordered (ok T k) ht
  have he := (h₂.trans h₃).trans h₄
  constructor
  · apply present_branch P T ξ k r _ t u hr h₁ he
    filter_upwards [smaller_side P,below_wall P hr h₂ (-1),
      below_wall P hr (h₂.trans h₃) (-1)] with e hc hm ho
    simp only [movingEdge,contact,shock] at hc hm ho
    rw [active,if_pos ho.le,if_pos hm.le,if_pos hc.le]
  apply present_branch P T ξ k r _ t u hr h₁ he
  filter_upwards [larger_side P,below_wall P hr h₂ 1,
    below_wall P hr (h₂.trans h₃) 1] with e hc hm ho
  simp only [movingEdge,contact,shock] at hc hm ho
  rw [active,if_pos ho.le,if_pos hm.le,if_neg (not_le.mpr hc)]

theorem first_sides :
    HasTraces P T ξ k r (contact a (T.points.get k)) t u (inlet (ok T k) P.α r)
      (buffer a P.α r) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ordered (ok T k) ht
  constructor
  · apply present_branch P T ξ k r _ t u hr (h₁.trans h₂) (h₃.trans h₄)
    filter_upwards [smaller_side P,above_wall P hr h₂ (-1),
      below_wall P hr h₃ (-1)] with e hm hc ho
    simp only [movingEdge,contact,shock] at hm hc ho
    rw [active,if_pos ho.le,if_pos hm.le,if_neg (not_le.mpr hc)]
  apply present_branch P T ξ k r _ t u hr (h₁.trans h₂) (h₃.trans h₄)
  filter_upwards [larger_side P,below_wall P hr h₃ 1] with e hm ho
  simp only [movingEdge,contact,shock] at hm ho
  rw [active,if_pos ho.le,if_neg (not_le.mpr hm)]

theorem second_sides :
    HasTraces P T ξ k r movingEdge t u (buffer a P.α r) (ambient r) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ordered (ok T k) ht
  constructor
  · apply present_branch P T ξ k r _ t u hr ((h₁.trans h₂).trans h₃) h₄
    filter_upwards [smaller_side P,above_wall P hr h₃ (-1)] with e ho hm
    simp only [movingEdge,contact,shock] at ho hm
    rw [active,if_pos ho.le,if_neg (not_le.mpr hm)]
  apply present_branch P T ξ k r _ t u hr ((h₁.trans h₂).trans h₃) h₄
  filter_upwards [larger_side P] with e ho
  simp only [movingEdge,contact,shock] at ho
  rw [active,if_neg (not_le.mpr ho)]

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.shock_sides
#print axioms Kasumi.BuriedWeak.first_sides
#print axioms Kasumi.BuriedWeak.second_sides
