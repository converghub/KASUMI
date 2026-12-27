import FiberAdd

namespace Kasumi.Fiber
open Cut Finset

open Set Filter Topology
def interval (I : Box ℚ) : Set ℝ := Set.Icc (I.1:ℝ) (I.2:ℝ)
def width (I : Box ℚ) := I.2-I.1
def bound (I : Box ℚ) := max |I.1| |I.2|

structure Focus (B : ℕ → Box ℚ) (z : ℝ) : Prop where
  covers : ∀ k, z ∈ interval (B k)
  tight : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, (width (B k):ℝ) < δ

variable {I : Box ℚ} {x y : ℝ}
theorem box_order (hx : x ∈ interval I) : I.1 ≤ I.2 := by
  exact_mod_cast hx.1.trans hx.2

theorem box_width (hx : x ∈ interval I) (hy : y ∈ interval I) : |x-y| ≤ (width I:ℝ) := by
  rw [width,Rat.cast_sub,abs_le]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

theorem box_bound (hx : x ∈ interval I) : |x| ≤ (bound I:ℝ) := by
  rw [bound,Rat.cast_max,Rat.cast_abs,Rat.cast_abs,abs_le]
  exact ⟨neg_le.mp ((neg_le_abs _).trans ((le_max_left ..))) |>.trans hx.1,
    hx.2.trans ((le_abs_self _).trans (le_max_right ..))⟩

variable {z : ℝ} {B : ℕ → Box ℚ} (h : Focus B z)
include h
namespace Focus
theorem left (k : ℕ) : ((B k).1:ℝ) ∈ interval (B k) :=
  ⟨le_rfl,(h.covers k).1.trans (h.covers k).2⟩
theorem right (k : ℕ) : ((B k).2:ℝ) ∈ interval (B k) :=
  ⟨(h.covers k).1.trans (h.covers k).2,le_rfl⟩
theorem near {S : Set ℝ} (hS : S ∈ 𝓝 z) : ∀ᶠ k in atTop, interval (B k) ⊆ S := by
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp hS
  filter_upwards [h.tight _ hδ] with k hk x hx
  exact hb (show dist x z < δ by rw [Real.dist_eq]; exact (box_width hx (h.covers k)).trans_lt hk)

end Focus
end Kasumi.Fiber
#print axioms Kasumi.Fiber.box_order
#print axioms Kasumi.Fiber.box_width
#print axioms Kasumi.Fiber.box_bound
#print axioms Kasumi.Fiber.Focus.left
#print axioms Kasumi.Fiber.Focus.right
#print axioms Kasumi.Fiber.Focus.near
