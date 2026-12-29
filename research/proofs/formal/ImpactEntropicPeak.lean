import ImpactEntropicSecant

/-! The complete entropy profile at a fixed width. Below the universal
inflection the profile has exactly one turning point. At or above
the inflection it decreases everywhere. The value assigned to peak
on this latter regime is the excluded left endpoint. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Set Echo

variable {x y z : ℝ}

theorem inflection_lt_one : inflection < 1 := inflection_interval.2.trans (by norm_num)

theorem negative_intercept (hx : 0 < x) (hi : x < inflection) :
    ∃ y ∈ Ioo inflection (1:ℝ), intercept x y < 0 := by
  have hu := inflection_lt_one
  have h₀ := secant_positive hx hi hu
  have hc : ContinuousOn (secant x) (Icc inflection 1) :=
    fun _ ht => (secant_continuous hx (hi.trans_le ht.1)).continuousWithinAt
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope (secant x)
    (fun t => x^2*(intercept x t/(t-x)^2)) hu hc
    (fun _ ht => secant_deriv hx (hi.trans ht.1) ht.2)
  rw [secant_cap hx (hi.trans hu),zero_sub] at he
  refine ⟨y,hy,lt_of_not_ge (fun h => ?_)⟩
  have hp := (mul_nonneg (sq_nonneg _) (div_nonneg h (sq_nonneg _))).trans_eq he
  exact (not_le.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr h₀) (sub_pos.mpr hu))) hp

theorem peak_exists (hx : 0 < x) (hi : x < inflection) :
    ∃ t ∈ Ioo inflection (1:ℝ), intercept x t = 0 := by
  obtain ⟨y,hy,hn⟩ := negative_intercept hx hi
  have hp := intercept_positive hx hi le_rfl
  have hc : ContinuousOn (intercept x) (Icc inflection y) := fun t ht =>
    (intercept_deriv x ((hx.trans hi).trans_le ht.1)
      (ht.2.trans_lt hy.2)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo' hy.1.le hc ⟨hn,hp⟩
  exact ⟨t,⟨ht.1,ht.2.trans hy.2⟩,he⟩

def peak (x : ℝ) := if h : 0 < x ∧ x < inflection then
  Classical.choose (peak_exists h.1 h.2) else x

theorem peak_spec (hx : 0 < x) (hi : x < inflection) :
    peak x ∈ Ioo inflection (1:ℝ) ∧ intercept x (peak x) = 0 := by
  rw [peak,dif_pos (And.intro hx hi)]
  exact Classical.choose_spec (peak_exists hx hi)

theorem peak_low (hi : inflection ≤ x) : peak x = x := by
  rw [peak,dif_neg (fun h => (not_lt.mpr hi) h.2)]

theorem peak_bounds (hx : 0 < x) (hu : x < 1) :
    x ≤ peak x ∧ inflection ≤ peak x ∧ peak x < 1 ∧ intercept x (peak x) = 0 := by
  rcases lt_or_ge x inflection with hi|hi
  · obtain ⟨⟨hl,hr⟩,he⟩ := peak_spec hx hi
    exact ⟨(hi.trans hl).le,hl.le,hr,he⟩
  rw [peak_low hi]
  exact ⟨le_rfl,hi,hu,intercept_zero x⟩

theorem intercept_left (hx : 0 < x) (hy : x < y) (hu : y < peak x) :
    0 < intercept x y := by
  have hi : x < inflection := lt_of_not_ge fun h => by
    rw [peak_low h] at hu
    exact hy.asymm hu
  rcases le_total y inflection with h|h
  · exact intercept_positive hx hy h
  have k := peak_spec hx hi
  exact k.2.symm.trans_lt (intercept_decreases hx hy.le h hu k.1.2)

theorem intercept_right (hx : 0 < x) (hs : x < 1) (hy : peak x < y) (hu : y < 1) :
    intercept x y < 0 := by
  obtain ⟨hl,hi,_,he⟩ := peak_bounds hx hs
  exact (intercept_decreases hx hl hi hy hu).trans_eq he

theorem rising (hx : 0 < x) (hy : x < y) (hz : y < z) (hs : z ≤ peak x) :
    secant x y < secant x z := by
  have hi : x < inflection := lt_of_not_ge fun h => by
    rw [peak_low h] at hs
    exact (not_le.mpr (hy.trans hz)) hs
  have hu := hs.trans_lt (peak_spec hx hi).1.2
  exact inc hz (fun _ ht => secant_deriv hx (hy.trans_le ht.1) (ht.2.trans_lt hu))
    (fun _ ht => mul_pos (sq_pos_of_pos hx) (div_pos
      (intercept_left hx (hy.trans ht.1) (ht.2.trans_le hs))
      (sq_pos_of_pos (sub_pos.mpr (hy.trans ht.1)))))

theorem falling (hx : 0 < x) (hy : x < y) (hr : peak x ≤ y) (hz : y < z) (hs : z < 1) :
    secant x z < secant x y := by
  have hu := hy.trans (hz.trans hs)
  have h := inc hz (fun _ ht => (secant_deriv hx (hy.trans_le ht.1) (ht.2.trans_lt hs)).neg)
    (fun _ ht => neg_pos.mpr (mul_neg_of_pos_of_neg (sq_pos_of_pos hx)
      (div_neg_of_neg_of_pos (intercept_right hx hu (hr.trans_lt ht.1) (ht.2.trans hs))
        (sq_pos_of_pos (sub_pos.mpr (hy.trans ht.1))))))
  exact neg_lt_neg_iff.mp h

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.inflection_lt_one
#print axioms Kasumi.Impact.Entropic.negative_intercept
#print axioms Kasumi.Impact.Entropic.peak_exists
#print axioms Kasumi.Impact.Entropic.peak_spec
#print axioms Kasumi.Impact.Entropic.peak_low
#print axioms Kasumi.Impact.Entropic.peak_bounds
#print axioms Kasumi.Impact.Entropic.intercept_left
#print axioms Kasumi.Impact.Entropic.intercept_right
#print axioms Kasumi.Impact.Entropic.rising
#print axioms Kasumi.Impact.Entropic.falling
