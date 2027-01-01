import free_virial

/-! A moving kinetic comparison may require a signed correction q. Its
sum with the radial kinetic excess must be nonnegative. The estimate
retains the separate factors for the sign of the dilation and the growth
of the correction. -/
noncomputable section
namespace Kasumi.FreeBoundary.Virial
open Set

variable {c P T : ℝ} {I M W K E C D : ℝ → ℝ}

theorem corrected_rate (h : Virial c P T 0 I M W K E C D) {t : ℝ}
    (hp : 0 < dilation c t) (ht : t ∈ Icc 0 T) {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hk : 0 ≤ K t - rate c t * M t + (rate c t)^2 * I t + q t)
    (hd : ∃ v, HasDerivAt q v t ∧ v ≤ -2 * rate c t * q t +
      L * (K t - rate c t * M t + (rate c t)^2 * I t + q t)) :
    ∃ v, HasDerivAt (fun s => relative c P I M W s + q s) v t ∧
      v ≤ (coefficient c * rate c t + L) * (relative c P I M W t + q t) := by
  obtain ⟨u,hu,he⟩ := h.energy t ht
  obtain ⟨v,hv,hq⟩ := hd
  have hr := rate_deriv hp
  have hw := ((hu.sub (hr.mul (h.force t ht))).add
    ((hr.pow 2).mul (h.inertia t ht))).sub ((potential_rate hp P).const_mul 2)
  refine ⟨_,hw.add hv,?_⟩
  rw [h.decompose ht]
  norm_num
  have hl := mul_nonneg hL (add_nonneg (h.elastic t ht) (h.volume t ht))
  by_cases hc : 0 ≤ c
  · rw [coefficient,if_pos hc]
    have ho : 0 ≤ rate c t := div_nonneg hc hp.le
    linarith only [he,hq,hl,mul_nonneg ho hk,mul_nonneg ho (h.volume t ht)]
  · rw [coefficient,if_neg hc]
    have ho : rate c t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_le.mp hc).le hp.le
    linarith only [he,hq,hl,mul_nonpos_of_nonpos_of_nonneg ho hk,
      mul_nonpos_of_nonpos_of_nonneg ho (h.elastic t ht)]

/-- For positive scale the product of the two integrating factors is
strictly positive, including at rest. -/
theorem corrected_bound (h : Virial c P T 0 I M W K E C D)
    (hp : ∀ s ∈ Icc 0 T, 0 < dilation c s) {q : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hk : ∀ s ∈ Icc 0 T, 0 ≤ K s - rate c s * M s + (rate c s)^2 * I s + q s)
    (hd : ∀ s ∈ Icc 0 T, ∃ v, HasDerivAt q v s ∧ v ≤ -2 * rate c s * q s +
      L * (K s - rate c s * M s + (rate c s)^2 * I s + q s))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    relative c P I M W t + q t ≤
      (relative c P I M W 0 + q 0) / (weight c t * Real.exp (-L * t)) := by
  let g := fun s => weight c s * Real.exp (-L * s) * (relative c P I M W s + q s)
  have aux (s) (hs : s ∈ Icc 0 T) : ∃ v, HasDerivAt g v s ∧ v ≤ 0 := by
    obtain ⟨v,hv,he⟩ := h.corrected_rate (hp s hs) hs hL (hk s hs) (hd s hs)
    have hw := (weight_rate (hp s hs)).mul ((hasDerivAt_id' s).const_mul (-L)).exp
    refine ⟨_,hw.mul hv,?_⟩
    have hwpos := mul_pos (weight_positive (hp s hs)) (Real.exp_pos (-L * s))
    linarith only [mul_le_mul_of_nonneg_left he hwpos.le]
  have hg : AntitoneOn g (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
    · obtain ⟨v,hv,_⟩ := aux s hs
      exact hv.continuousAt.continuousWithinAt
    · obtain ⟨v,hv,_⟩ := aux s (interior_subset hs)
      exact hv.differentiableAt.differentiableWithinAt
    · obtain ⟨v,hv,he⟩ := aux s (interior_subset hs)
      exact hv.deriv.le.trans he
  apply (le_div_iff₀ (mul_pos (weight_positive (hp t ht)) (Real.exp_pos _))).mpr
  rw [mul_comm]
  have h₀ : weight c 0 = 1 := by simp [weight,dilation]
  simpa only [g,h₀,mul_zero,Real.exp_zero,one_mul] using
    hg (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1

theorem corrected_zero (h : Virial c P T 0 I M W K E C D)
    (hp : ∀ s ∈ Icc 0 T, 0 < dilation c s) {q : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hk : ∀ s ∈ Icc 0 T, 0 ≤ K s - rate c s * M s + (rate c s)^2 * I s + q s)
    (hd : ∀ s ∈ Icc 0 T, ∃ v, HasDerivAt q v s ∧ v ≤ -2 * rate c s * q s +
      L * (K s - rate c s * M s + (rate c s)^2 * I s + q s))
    (hi : relative c P I M W 0 + q 0 = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    relative c P I M W t + q t = 0 := by
  apply le_antisymm
  · simpa only [hi,zero_div] using h.corrected_bound hp hL hk hd ht
  · rw [h.decompose ht]
    linarith only [hk t ht,h.elastic t ht,h.volume t ht]

end Kasumi.FreeBoundary.Virial
end

#print axioms Kasumi.FreeBoundary.Virial.corrected_rate
#print axioms Kasumi.FreeBoundary.Virial.corrected_bound
#print axioms Kasumi.FreeBoundary.Virial.corrected_zero
