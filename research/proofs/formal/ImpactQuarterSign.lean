import ImpactEchoKernel

/-! A sign lemma used twice, first in the caloric exponent and then
in the pressure ratio. It is an endpoint Hermite interpolation test. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

theorem hermite {f g j k : ℝ → ℝ} {u v x : ℝ}
    (d₁ : ∀ t ∈ Icc u v, HasDerivAt f (g t) t)
    (d₂ : ∀ t ∈ Icc u v, HasDerivAt g (j t) t)
    (d₃ : ∀ t ∈ Icc u v, HasDerivAt j (k t) t)
    (down : ∀ t ∈ Ioo u v, k t < 0)
    (hu : f u = 0) (hg : g u = 0) (hv : 0 ≤ f v)
    (hx : x ∈ Ioo u v) : 0 < f x := by
  have m : StrictAntiOn j (Icc u v) := by
    intro l hl r hr h
    have hs : Icc l r ⊆ Icc u v := Icc_subset_Icc hl.1 hr.2
    have step := inc h (fun t ht => (d₃ t (hs ht)).neg)
      (fun t ht => neg_pos.mpr (down t ⟨hl.1.trans_lt ht.1,ht.2.trans_le hr.2⟩))
    exact neg_lt_neg_iff.mp step
  apply lt_of_not_ge
  intro hn
  have h₁ : Icc u x ⊆ Icc u v := Icc_subset_Icc le_rfl hx.2.le
  obtain ⟨a,ha,ea⟩ := exists_hasDerivAt_eq_slope f g hx.1
    (fun t ht => (d₁ t (h₁ ht)).continuousAt.continuousWithinAt)
    (fun t ht => d₁ t (h₁ (Ioo_subset_Icc_self ht)))
  have ga : g a ≤ 0 := by
    rw [ea,hu,sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg hn (sub_pos.mpr hx.1).le
  have h₂ : Icc u a ⊆ Icc u v := Icc_subset_Icc le_rfl (ha.2.trans hx.2).le
  obtain ⟨b,hb,eb⟩ := exists_hasDerivAt_eq_slope g j ha.1
    (fun t ht => (d₂ t (h₂ ht)).continuousAt.continuousWithinAt)
    (fun t ht => d₂ t (h₂ (Ioo_subset_Icc_self ht)))
  have jb : j b ≤ 0 := by
    rw [eb,hg,sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg ga (sub_pos.mpr ha.1).le
  have bn := h₂ (Ioo_subset_Icc_self hb)
  have dec (y : ℝ) (h : y ∈ Ioo x v) : g y < 0 := by
    have hs : Icc a y ⊆ Icc u v := Icc_subset_Icc ha.1.le h.2.le
    have he := inc (ha.2.trans h.1) (fun t ht => (d₂ t (hs ht)).neg)
      (fun t ht => neg_pos.mpr ((m bn (hs (Ioo_subset_Icc_self ht)) (hb.2.trans ht.1)).trans_le jb))
    exact (neg_lt_neg_iff.mp he).trans_le ga
  have hs : Icc x v ⊆ Icc u v := Icc_subset_Icc hx.1.le le_rfl
  have he := inc hx.2 (fun t ht => (d₁ t (hs ht)).neg)
    (fun t ht => neg_pos.mpr (dec t ht))
  exact (not_lt.mpr (hn.trans hv)) (neg_lt_neg_iff.mp he)

theorem log_four : Real.log 4 < 3/2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<4),
    show (3:ℝ)/2 = ↑(10:ℕ) * (3/20:ℝ) by norm_num,Real.exp_nat_mul]
  exact lt_of_lt_of_le (show (4:ℝ) < (3/20+1)^10 by norm_num)
    (pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) _)

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.hermite
#print axioms Kasumi.Impact.Echo.log_four
