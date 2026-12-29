import ImpactEndpoints

/-! Sharp minimax order for a variable impedance experiment. The
lower bound covers every terminating adaptive policy over the entire
continuum of settings. The upper bound uses two specified pressures. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

def globalRate (k e : ℝ) := min 1 (e/(k-1))
def stepSize (o : Shot) (L : Load) (c : Fluid) := min (interiorWidth o c / 2) (2/noiseCost o L)
def globalLow (o : Shot) (L : Load) (c : Fluid) := heatSlope o * stepSize o L c / 2
def globalHigh (o : Shot) (L : Load) := max o.radius (sweepHeat o L)

variable {o : Shot} {L : Load} {c : Fluid} {k e r : ℝ}
  (hc : Fits o c) (hs : signal o L c = critical hc) (hi : c.g.γ < o.G)
  (hk : k ∈ Ioc (1:ℝ) (3/2)) (he : 0 < e)

include hk he in
theorem rate_pos : 0 < globalRate k e := lt_min one_pos (div_pos he (sub_pos.mpr hk.1))

include hi in
theorem step_pos (L : Load) : 0 < stepSize o L c :=
  lt_min (half_pos (interior_pos hi)) (div_pos zero_lt_two (noise_pos o L))

include hi in
theorem global_low_pos (L : Load) : 0 < globalLow o L c :=
  half_pos (mul_pos (heatSlope_pos o) (step_pos hi L))

theorem global_high_pos (o : Shot) (L : Load) : 0 < globalHigh o L :=
  o.radius_pos.trans_le (le_max_left _ _)

include hk he in
theorem adaptive_upper (h : narrow o L) :
    Safe o L e (globalHigh o L * globalRate k e) (endpoints o L hk.1.le e) := by
  intro a ha z hz
  apply (endpoint_guarantee h hk e a ha z hz).trans
  rw [globalRate,mul_min_of_nonneg _ _ (global_high_pos o L).le,mul_one]
  exact min_le_min (le_max_left _ _)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_pos he (sub_pos.mpr hk.1)).le)

include hi in
theorem global_step : stepSize o L c * globalRate k e < interiorWidth o c := by
  have h := mul_le_of_le_one_right (step_pos hi L).le (min_le_left 1 (e/(k-1)))
  exact h.trans_lt ((min_le_left _ _).trans_lt (half_lt_self (interior_pos hi)))

include hk he in
theorem global_scale : noiseCost o L * (k-1) * (stepSize o L c * globalRate k e) ≤ 2*e := by
  have h₁ := (le_div_iff₀ (noise_pos o L)).mp (min_le_right (interiorWidth o c / 2)
    (2/noiseCost o L))
  have h₂ := (le_div_iff₀ (sub_pos.mpr hk.1)).mp (min_le_right 1 (e/(k-1)))
  have h₃ := mul_le_mul h₁ h₂ (mul_pos (rate_pos hk he) (sub_pos.mpr hk.1)).le zero_le_two
  unfold stepSize globalRate
  convert h₃ using 1
  ring

include hc hs hi hk he in
theorem adaptive_lower {D : Shot.Policy (Interval k)} (hd : Safe o L e r D) :
    globalLow o L c * globalRate k e < r := by
  have ht := mul_pos (step_pos hi L) (rate_pos hk he)
  obtain ⟨a,b,ha,hb,hg,hl,hr,h₀⟩ := pitch_pair hc hs ht (global_step hi)
  have hab := hl.trans hr
  have hv : ∀ u ∈ Icc (1:ℝ) k, |swept o L b u-swept o L a u| ≤ 2*e := by
    intro u hu
    have h₁ := sweep_equal ha hb (fold_narrow hc hs) ⟨hu.1,hu.2.trans hk.2⟩ hab h₀
    rw [hg] at h₁
    exact h₁.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_right hu.2 1) (noise_pos o L).le) ht.le).trans (global_scale hk he))
  have hp := (heat_gap_lower hb ha hab).trans_le (price_floor ha hb hv hd)
  rw [hg] at hp
  rw [globalLow]
  linarith only [hp]

include hc hs hi in
theorem adaptive_order :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ k ∈ Ioc (1:ℝ) (3/2), ∀ e > 0,
      (∃ D : Shot.Policy (Interval k), Safe o L e (u * globalRate k e) D) ∧
      ∀ (D : Shot.Policy (Interval k)) (r : ℝ), Safe o L e r D → l * globalRate k e < r := by
  refine ⟨globalLow o L c,globalHigh o L,global_low_pos hi L,global_high_pos o L,
    fun k h e v => ⟨⟨_,adaptive_upper h v (fold_narrow hc hs)⟩,?_⟩⟩
  exact fun _ _ hd => adaptive_lower hc hs hi h v hd

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.rate_pos
#print axioms Kasumi.Impact.Echo.step_pos
#print axioms Kasumi.Impact.Echo.global_low_pos
#print axioms Kasumi.Impact.Echo.global_high_pos
#print axioms Kasumi.Impact.Echo.adaptive_upper
#print axioms Kasumi.Impact.Echo.global_step
#print axioms Kasumi.Impact.Echo.global_scale
#print axioms Kasumi.Impact.Echo.adaptive_lower
#print axioms Kasumi.Impact.Echo.adaptive_order
