import FiberPadding

namespace Kasumi.Fiber
open Cut Finset

open PressureScan Filter Topology
variable {n : ℕ} (A : Line ℚ n) {I : Box ℚ} (v : Vec ℝ n)

theorem margin_pos : 0 ≤ margin A v := by
  rw [margin_q]
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  exact mul_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    (by simp [gap])

theorem dominates {x : ℝ} (hx : x ∈ interval I) :
    q (atValue (lr A) x) v ≤ q (mr (pad A I)) v := by
  rw [pad_q,affine,affine]
  have h₁ : x-(I.1:ℝ) ≤ width I := by
    rw [width,Rat.cast_sub];linarith only [hx.2]
  linarith only [mul_le_mul_of_nonneg_left (margin_slope A v) (sub_nonneg.mpr hx.1),
    mul_le_mul_of_nonneg_right h₁ (margin_pos A v)]

variable {z : ℝ} {B : ℕ → Box ℚ}
theorem pad_limit (hf : Focus B z) : Tendsto (fun k => q (mr (pad A (B k))) v) atTop
    (𝓝 (q (atValue (lr A) z) v)) := by
  simp only [pad_q,affine]
  have hh := ((hf.to_left.const_sub 1).mul_const (q (lr A).1 v)).add
    (hf.to_left.mul_const (q (lr A).2 v))
  simpa using hh.add (hf.to_width.mul_const (margin A v))

def neg (A : Mat ℚ n) : Bool := (checkPivot n A).isSome

theorem neg_iff (M : Mat ℚ n) : neg M=true ↔ ¬Positive (mr M) := by
  have hx := correct (mr M)
  rw [witness_real] at hx
  rw [neg,same_pivot]
  cases he : witness n M with
  | none =>
    rw [he] at hx
    exact iff_of_false (by simp) (fun h => h hx)
  | some w =>
    rw [he] at hx
    exact iff_of_true rfl (fun h => not_le_of_gt (show q (mr M) (vr w) < 0 from hx) (h _))

def reject (L : System n) (I : Box ℚ) :=
  L.any fun A => neg (pad A I)

theorem reject_sound (L : System n) (ht : reject L I=true) : ¬Solvable L I := by
  obtain ⟨A,ha,hm⟩ := List.any_eq_true.mp ht
  rintro ⟨x,hx,hy⟩
  exact (neg_iff _).mp hm fun w =>
    (hy (lr A) (List.mem_map_of_mem ha) w).trans (dominates _ _ hx)

theorem reject_finds (L : System n) (hf : Focus B z) (hp : ¬Fits L z) :
    ∀ᶠ k in atTop, reject L (B k)=true := by
  simp only [Fits,Kind,allowed] at hp
  push_neg at hp
  obtain ⟨C,hc,w,hw⟩ := hp
  obtain ⟨D,hd,rfl⟩ := List.mem_map.mp hc
  filter_upwards [(pad_limit D w hf).eventually (gt_mem_nhds hw)] with k hk
  exact List.any_eq_true.mpr ⟨D,hd,(neg_iff _).mpr fun h =>
    not_le_of_gt (show q (mr (pad D (B k))) w < 0 from hk) (h _)⟩

end Kasumi.Fiber
#print axioms Kasumi.Fiber.margin_pos
#print axioms Kasumi.Fiber.dominates
#print axioms Kasumi.Fiber.pad_limit
#print axioms Kasumi.Fiber.neg_iff
#print axioms Kasumi.Fiber.reject_sound
#print axioms Kasumi.Fiber.reject_finds
