import ImpactTwinRay

/-! For the larger fan, the axial velocities agree on exactly one
interior ray. Its speed depends only on the fitted incident gases. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

def velocityRay (S T : Stack) := firstRay S +
  (firstRay S - firstRay T) * Fan.slope T.gas.post /
    (Fan.slope S.gas.post - Fan.slope T.gas.post)

variable {o : Shot} {a b : Fluid} {S T : Stack} {s : ℝ}

theorem line_affine (hn : S.gas.delta S.liquid.load < 0) (s : ℝ) :
    lineVelocity S s = S.gas.v + Fan.slope S.gas.post * (s - firstRay S) := by
  rw [lineVelocity,Fan.v,Fan.C,firstRay,S.gas.rear_fan _ hn,←Fan.slope_eq,Fan.head]
  ring

namespace Twin

variable (p : Twin o a b S T)
include p

theorem gas_speed : S.gas.v = T.gas.v := by
  rw [p.gas,p.other]
  exact p.first.v.trans p.second.v.symm

theorem gas_exponent : S.gas.post.g.γ < T.gas.post.g.γ := by
  rw [p.gas,p.other]
  exact p.order

theorem gas_density : S.gas.post.ρ = T.gas.post.ρ := by
  rw [p.gas,p.other]
  exact (post_density p.first).trans (post_density p.second).symm

theorem steeper : Fan.slope T.gas.post < Fan.slope S.gas.post := by
  unfold Fan.slope
  exact div_lt_div_of_pos_left zero_lt_two (add_pos (zero_lt_one.trans S.gas.post.g.exponent)
    zero_lt_one) (add_lt_add_right p.gas_exponent _)

theorem velocity_formula (s : ℝ) :
    lineVelocity S s - lineVelocity T s =
      (s - velocityRay S T) * (Fan.slope S.gas.post - Fan.slope T.gas.post) := by
  rw [line_affine p.released.1,line_affine p.released.2,p.gas_speed,velocityRay,sub_mul,
    add_mul,div_mul_cancel₀ _ (sub_pos.mpr p.steeper).ne']
  ring

theorem velocity_inner : velocityRay S T ∈ Ioo (firstRay S) (lastRay S) := by
  have h₁ : firstRay T < firstRay S := p.heads
  have h₂ : lastRay S < lastRay T := p.tips
  have hs := line_strict T h₂
  rw [(line_end p.released.2).1,←p.common.water,←(line_end p.released.1).1] at hs
  have ht := sub_pos.mpr hs
  rw [p.velocity_formula] at ht
  exact ⟨lt_add_of_pos_right _ (div_pos (mul_pos (sub_pos.mpr h₁) (Fan.slope_pos _))
    (sub_pos.mpr p.steeper)),sub_pos.mp (pos_of_mul_pos_left ht (sub_pos.mpr p.steeper).le)⟩

theorem velocity_meets :
    lineVelocity S (velocityRay S T) = lineVelocity T (velocityRay S T) := by
  rw [←sub_eq_zero,p.velocity_formula,sub_self,zero_mul]

theorem normal_split (hs : s ∈ Ioo (firstRay T) (lastRay T)) :
    (normal S s < normal T s ↔ s < velocityRay S T) ∧
    (normal S s = normal T s ↔ s = velocityRay S T) ∧
    (normal T s < normal S s ↔ velocityRay S T < s) := by
  have hm := p.velocity_inner
  rw [normal,normal,ray_inner (Ioo_subset_Icc_self hs)]
  rcases le_or_gt s (firstRay S) with h|h
  · have h₁ := h.trans_lt hm.1
    rw [ray_before h,(line_start p.released.1).1,p.gas_speed,←(line_start p.released.2).1]
    have h₂ := line_strict T hs.1
    exact ⟨iff_of_true h₂ h₁,iff_of_false h₂.ne h₁.ne,
      iff_of_false (not_lt.mpr h₂.le) (not_lt.mpr h₁.le)⟩
  rcases le_or_gt (lastRay S) s with k|k
  · have h₁ := hm.2.trans_le k
    rw [ray_after k,(line_end p.released.1).1,p.common.water,←(line_end p.released.2).1]
    have h₂ := line_strict T hs.2
    exact ⟨iff_of_false (not_lt.mpr h₂.le) (not_lt.mpr h₁.le),
      iff_of_false h₂.ne' h₁.ne',iff_of_true h₂ h₁⟩
  have hk := sub_pos.mpr p.steeper
  rw [ray_inner ⟨h.le,k.le⟩]
  refine ⟨?_,?_,?_⟩
  · rw [←sub_neg,p.velocity_formula]
    exact ⟨fun h' => sub_neg.mp (neg_of_mul_neg_left h' hk.le),
      fun h' => mul_neg_of_neg_of_pos (sub_neg.mpr h') hk⟩
  · rw [←sub_eq_zero,p.velocity_formula,mul_eq_zero,or_iff_left hk.ne',sub_eq_zero]
  rw [←sub_pos,p.velocity_formula]
  exact ⟨fun h' => sub_pos.mp (pos_of_mul_pos_left h' hk.le),
    fun h' => mul_pos (sub_pos.mpr h') hk⟩

end Twin

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.line_affine
#print axioms Kasumi.Impact.Echo.Twin.gas_speed
#print axioms Kasumi.Impact.Echo.Twin.gas_exponent
#print axioms Kasumi.Impact.Echo.Twin.gas_density
#print axioms Kasumi.Impact.Echo.Twin.steeper
#print axioms Kasumi.Impact.Echo.Twin.velocity_formula
#print axioms Kasumi.Impact.Echo.Twin.velocity_inner
#print axioms Kasumi.Impact.Echo.Twin.velocity_meets
#print axioms Kasumi.Impact.Echo.Twin.normal_split
