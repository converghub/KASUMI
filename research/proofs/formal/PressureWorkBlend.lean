import PressureWorkStrictSegment
import PressureWorkSavings

/-! Blending two independent certificates with directed bounds on the quadratic terms. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable {u : Vec E} {p q : Vec V} {x : Joint V E}
  (hx : Carries g u p x) (hq : Solves g u q)

variable {y : Joint V E} (hy : Carries g u p y)
  {U W₁ C b : ℝ} (hu : square g x ≤ U) (hv : square g y ≤ W₁)
  (hc : C ≤ square g (x-y)) (hb : b ∈ Set.Icc (0:ℝ) 1)

include hx hy in
omit [Fintype V] in
theorem carries_blend (r : ℝ) : Carries g u p (convex r x y) := by
  rw [Carries,convex,map_add,map_smul,map_smul,show load g x=_ from hx,
    show load g y=_ from hy]
  module

include hu hv hc hb in
theorem blend_cost : square g (convex b x y) ≤ parabola U W₁ C b := by
  rw [square_mix,parabola]
  have hh := sub_nonneg.mpr hb.2
  exact sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left hu hh)
    (mul_le_mul_of_nonneg_left hv hb.1))
    (mul_le_mul_of_nonneg_left hc (mul_nonneg hb.1 hh))

include hu hv hc hx hy hq
theorem blend_bound (hb : b ∈ Set.Icc (0:ℝ) 1) : energy g (p-q) ≤ parabola U W₁ C b := by
  rw [energy_swap]
  exact (error_upper g (carries_blend g hx hy b) hq).trans (blend_cost g hu hv hc hb)

theorem blend_best (h₀ : 0 ≤ C) :
    energy g (p-q) ≤ parabola U W₁ C (best U W₁ C) ∧
    parabola U W₁ C (best U W₁ C) ≤ min U W₁ :=
  ⟨blend_bound g hx hq hy hu hv hc (best_mem ..),dominates _ _ _ h₀⟩

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.carries_blend
#print axioms Kasumi.PressureWork.blend_cost
#print axioms Kasumi.PressureWork.blend_bound
#print axioms Kasumi.PressureWork.blend_best
