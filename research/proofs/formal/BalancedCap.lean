import BalancedPower

/-! For a known mean and a bound on the pooled variance, the centred pair of largest admissible width is also the maximizer under the stated condition. -/
noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

variable {c : Range}

theorem variance_any (hn : 2≤N) (hp : Pair N S T) (hb : b.lo<b.hi)
    (hd : |lastGap N S T|=amplitude b N) (hm : mean S=midpoint b) :
    span b^2/2≤variance S T := by
  rcases le_total (inverse T) (inverse S) with hg|hg
  · exact lower_spread hn hp hb ((oriented hn hp hg).trans hd) hm
  rw [flip_variance hn hp]
  exact lower_spread hn (swapped hp) hb
    ((oriented hn (swapped hp) hg).trans ((abs_sub_comm _ _).trans hd)) ((same_mean hn hp).symm.trans hm)

theorem limited (hn : 2≤N) (hp : Pair N S T) (hb : b.lo<b.hi)
    (ha : variance S T≤span b^2/2) (hc : c.lo<c.hi)
    (he : |lastGap N S T|=amplitude c N) (hm : mean S=midpoint c) :
    span c≤span b := by
  have hu : 0≤span b := by unfold span;linarith only [hb]
  have hv := (variance_any hn hp hc he hm).trans ha
  by_contra! h
  linarith only [hv,pow_lt_pow_left₀ h hu (by decide : 2≠0)]

theorem cap (hn : 2≤N) (hp : Pair N S T) (hb : b.lo<b.hi)
    (ha : variance S T≤span b^2/2) :
    |lastGap N S T|≤amplitude b N := by
  rcases (abs_nonneg (lastGap N S T)).eq_or_lt with h|h
  · exact h.ge.trans (amp_pos ..)
  obtain ⟨c,hc,_,_,he,hm⟩ := center_exists hn hp h
  exact he.trans_le (amplitude_mono (limited hn hp hb ha hc he hm) N)

theorem coefficient_mono (b : Range) (N : ℕ) :
    Monotone (coefficient N b) := fun _ _ h =>
  mul_le_mul_of_nonneg_left (sub_le_sub_right h _)
    (mul_nonneg (by positivity) (amp_pos ..))

theorem fixed_variance (hn : 2≤N) (hp : Pair N S T) (hb : b.lo<b.hi)
    (hr : resolved a b N) (hm : mean S=midpoint b)
    (ha : variance S T≤span b^2/2) :
    |inverse S-inverse T|≤splitRate b N := by
  rcases (abs_nonneg (lastGap N S T)).eq_or_lt with h|h
  · have hv : lastGap N S T=0 := abs_eq_zero.mp h.symm
    have hh := (signed_equiv hn hp).1
    have hu := (signed_equiv hn hp).2
    rw [hv,mul_zero] at hh hu
    have hg := le_antisymm (hu.mp le_rfl) (le_of_not_gt fun he => (lt_irrefl _) (hh.mpr he))
    rw [hg,sub_self,abs_zero]
    exact rate_nonneg b (by omega)
  obtain ⟨c,hc,hl,hu,he,hv⟩ := center_exists hn hp h
  have hs := limited hn hp hb ha hc he hv
  have h₁ := hm.symm.trans hv
  have hl' : b.lo≤c.lo := by unfold midpoint at h₁;unfold span at hs;linarith only [h₁,hs]
  have hu' : c.hi≤b.hi := by unfold midpoint at h₁;unfold span at hs;linarith only [h₁,hs]
  obtain ⟨hw,z,hz,hf⟩ := abs_response hn hp hc hl hu he hv
  have h₂ := mul_le_mul_of_nonneg_left (pole_limits (N+2) z hz).2 hw
  have h₃ := mul_le_mul_of_nonneg_right (coefficient_mono c N ha) (pole_pos (N+2) a.strong).le
  linarith only [hf,h₂,h₃,compensated hn hs hr,nested_rate hn hc hl' hu']

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.variance_any
#print axioms Kasumi.Buried.Moment.Balanced.limited
#print axioms Kasumi.Buried.Moment.Balanced.cap
#print axioms Kasumi.Buried.Moment.Balanced.coefficient_mono
#print axioms Kasumi.Buried.Moment.Balanced.fixed_variance
