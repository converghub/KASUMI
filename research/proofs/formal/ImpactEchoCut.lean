import ImpactEchoSlope

/-! Convert the ordered logarithmic slopes into a single signed linear
minorant with a constant positive multiplier across the full release. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set Real

variable {a b h z : ℝ}

theorem density_mono (p : Range a b h) : MonotoneOn (density a h) (Icc (-h) h) := by
  intro x hx y hy hxy
  unfold density
  apply Real.exp_le_exp.mpr
  have hs : Icc x y ⊆ Icc (-h) h := Icc_subset_Icc hx.1 hy.2
  have ha := zero_lt_one.trans p.first
  exact weakInc hxy (fun _ hu => log_deriv h p.first (domain p (hs hu)).1)
    (fun _ hu => div_nonneg (by positivity) (mul_pos zero_lt_two
      (domain p (hs (Ioo_subset_Icc_self hu))).1).le)

theorem mid_mem (p : Range a b h) : (0:ℝ) ∈ Icc (-h) h :=
  ⟨neg_nonpos.mpr p.width.le,p.width.le⟩

theorem cut (p : Range a b h) :
    ∃ x ∈ Icc 0 h, ∀ z ∈ Icc (-h) h,
      (z ≤ x ∧ ratio a b h z ≤ 0) ∨ (x ≤ z ∧ 0 ≤ ratio a b h z) := by
  by_cases he : ratio a b h h ≤ 0
  · exact ⟨h,⟨p.width.le,le_rfl⟩,fun z hz => .inl ⟨hz.2,
      ((ratio_mono p).monotoneOn hz ⟨(mid_mem p).1.trans p.width.le,le_rfl⟩ hz.2).trans he⟩⟩
  have hs : Icc 0 h ⊆ Icc (-h) h := Icc_subset_Icc (mid_mem p).1 le_rfl
  obtain ⟨x,hx,hq⟩ := intermediate_value_Icc p.width.le ((ratio_cont p).mono hs)
    (show (0:ℝ) ∈ Icc (ratio a b h 0) (ratio a b h h) from
      ⟨(neg_pos.mp (base p).1).le,le_of_not_ge he⟩)
  refine ⟨x,hx,fun z hz => ?_⟩
  rcases le_total z x with hl|hr
  · exact .inl ⟨hl,((ratio_mono p).monotoneOn hz (hs hx) hl).trans_eq hq⟩
  exact .inr ⟨hr,hq.symm.le.trans ((ratio_mono p).monotoneOn (hs hx) hz hr)⟩

theorem tangent (a b h z : ℝ) :
    density a h z * ratio a b h z ≤ density b h z - density a h z := by
  have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (ratio a b h z))
    (Real.exp_pos (logSlope a h z)).le
  unfold ratio at ht
  rw [←exp_add,add_sub_cancel] at ht
  unfold density ratio
  linarith only [ht]

theorem minorant (p : Range a b h) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ Icc (-h) h,
      c * ratio a b h z ≤ density b h z - density a h z := by
  obtain ⟨x,hx,hq⟩ := cut p
  have hu : x ∈ Icc (-h) h := ⟨(mid_mem p).1.trans hx.1,hx.2⟩
  refine ⟨density a h x,Real.exp_pos _,fun z hz => le_trans ?_ (tangent a b h z)⟩
  rcases hq z hz with ⟨hl,hs⟩|⟨hr,hs⟩
  · exact mul_le_mul_of_nonpos_right (density_mono p hz hu hl) hs
  exact mul_le_mul_of_nonneg_right (density_mono p hu hz hr) hs

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.density_mono
#print axioms Kasumi.Impact.Echo.mid_mem
#print axioms Kasumi.Impact.Echo.cut
#print axioms Kasumi.Impact.Echo.tangent
#print axioms Kasumi.Impact.Echo.minorant
