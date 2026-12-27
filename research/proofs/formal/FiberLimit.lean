import FiberBoxes

namespace Kasumi.Fiber
open Cut Finset

open Set Filter Topology
variable {B : ℕ → Box ℚ} {z : ℝ} (h : Focus B z)
include h
namespace Focus
theorem tends {f : ℕ → ℝ} (hf : ∀ k, f k ∈ interval (B k)) :
    Tendsto f atTop (𝓝 z) := by
  intro S hS
  change ∀ᶠ k in atTop, f k ∈ S
  filter_upwards [h.near hS] with k hk
  exact hk (hf k)

theorem to_left : Tendsto (fun k => ((B k).1:ℝ)) atTop (𝓝 z) := h.tends h.left
theorem to_right : Tendsto (fun k => ((B k).2:ℝ)) atTop (𝓝 z) := h.tends h.right

theorem to_width : Tendsto (fun k => (width (B k):ℝ)) atTop (𝓝 0) := by
  simpa [width] using h.to_right.sub h.to_left

theorem to_bound : Tendsto (fun k => (bound (B k):ℝ)) atTop (𝓝 |z|) := by
  simpa [bound] using h.to_left.abs.max h.to_right.abs

end Focus
end Kasumi.Fiber
#print axioms Kasumi.Fiber.Focus.tends
#print axioms Kasumi.Fiber.Focus.to_left
#print axioms Kasumi.Fiber.Focus.to_right
#print axioms Kasumi.Fiber.Focus.to_width
#print axioms Kasumi.Fiber.Focus.to_bound
