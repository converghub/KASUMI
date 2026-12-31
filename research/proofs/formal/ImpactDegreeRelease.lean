import ImpactDegreePower

/-! Classification of hidden radical cancellations at an exact release reading. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Degree
open IntermediateField Module

variable {K L : FieldQ} {a b c u v x y z : ℝ}

/-- The pressure residual has the form 1 + x − y = R^(m/n), where
x², y² and R are rational and 0 < R < 1. This shows that no high
degree cancellation is missed by testing the first two powers. -/
theorem release_square (hx : x^2 ∈ K) (hy : y^2 ∈ K) (hx0 : 0 ≤ x)
    {n : ℕ} (hn : n ≠ 0) (h : (1+x-y)^n ∈ K) : (1+x-y)^2 ∈ K := by
  let L := step K x hx
  have ha : 1+x ∈ L := L.add_mem L.one_mem (self hx)
  have hb : -y ∈ L := by
    by_contra hb
    have hc : (-y)^2 ∈ L := by rw [neg_sq]; exact incl hx hy
    rw [sub_eq_add_neg] at h
    exact square_out ha (by linarith) hb hc (power_descent ha hc hn (incl hx h))
  exact in_step_square hx (by rw [sub_eq_add_neg]; exact L.add_mem ha hb) hn h

theorem release_cancel (hx : x^2 ∈ K) (hy : y^2 ∈ K) (hx0 : 0 ≤ x)
    (hz : 1+x-y < 1) (h : (1+x-y)^2 ∈ K) : y = 1 ∨ x ∈ K ∧ y ∈ K := by
  by_cases he : y = 1
  · exact Or.inl he
  let z := 1+x-y
  let w := z^2+1-x^2-y^2
  have hw0 : w ≠ 0 := by
    rw [show w = 2*(1+x)*(1-y) by unfold w z; ring]
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr (Ne.symm he))
  have hw : w ∈ K := K.sub_mem (K.sub_mem (K.add_mem h K.one_mem) hx) hy
  have h4 : (4:ℝ) ∈ K := by simpa using rat_mem K 4
  have hk : z ∈ K := by
    apply (scaled_iff (K.mul_mem h4 hw) (mul_ne_zero (by norm_num) hw0)).mp
    rw [show 4*w*z = w^2+4*z^2-4*x^2*y^2 by unfold w z; ring]
    exact K.sub_mem (K.add_mem (K.pow_mem hw 2) (K.mul_mem h4 h))
      (K.mul_mem (K.mul_mem h4 hx) hy)
  have hm : x+(-y) ∈ K := by
    rw [show x+(-y) = z-1 by dsimp [z]; ring]
    exact K.sub_mem hk K.one_mem
  obtain ⟨a,b⟩ := both_roots hx (by rw [neg_sq]; exact hy) hm (by linarith)
  exact Or.inr ⟨a,by simpa using K.neg_mem b⟩

end Kasumi.Impact.Envelope.Degree
#print axioms Kasumi.Impact.Envelope.Degree.release_square
#print axioms Kasumi.Impact.Envelope.Degree.release_cancel
