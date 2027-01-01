import release_interaction
import release_thermal

/-! Integrated losses per unit reference area through time one. The
new gas shock replaces the incoming water shock. The solid fronts
continue throughout, and the smooth rarefaction has no loss term. -/
noncomputable section
namespace Kasumi.Release
open Kasumi.Transmission Set

def thinHeat (b : Branch) :=
  hit b * heatRate (pattern b edge) +
  (1-hit b)*(heatRate (gasWaves b edge) + heatRate (solidWaves b))

theorem mechanical_rate (b : Branch) (g : ℝ) : heatRate (pattern b g) = emitted b := by
  have he : loss solid (P x) (P x) = 0 := by simp [loss]
  unfold pattern tailWaves
  split
  · next h =>
    simp [heatRate,emitted,contactP,surface,interface,back,retreat,contact,reflected,axialWave,h,he]
  · simp [heatRate,emitted,contactP,surface,interface,back,retreat,leading,contact,reflected,axialWave,
      add_assoc]

theorem gas_output (b : Branch) : heatRate (gasWaves b edge) ∈ Ioc 0 0.00256 := by
  have hp : 1 < lo b^4 := one_lt_pow₀ (lo_spec b).1.1 (by norm_num)
  have hq : lo b^4 < 1.3 := by
    have ht := pow_lt_pow_left₀ (lo_spec b).1.2 (zero_lt_one.trans (lo_spec b).1.1).le
      (by norm_num : 4 ≠ 0)
    rw [(hi_spec b).2] at ht
    exact ht.trans (post (bracket b)).2.2
  have ha := stretch_spec air hp.le
  have hw := stretch_spec water hp.le
  have he : J air (lo b^4) = J water (lo b^4) :=
    (falling air).injOn ha.1 hw.1 (ha.2.trans hw.2.symm)
  have hs : speed air 1 (lo b^4) < 2 := by
    have hv := (water_lax hp hq).2.2
    rw [speed,J_base,gas_jump hp,he,mul_div_assoc]
    rw [speed,J_base] at hv
    linarith only [hv]
  have hj : 0.875 ≤ J air (lo b^4) := by
    have hd : 1/(J air (lo b^4))^2 = lo b^4 := by
      simpa [pressure,air] using ha.2
    have hk := (div_lt_iff₀ (pow_pos ha.1.1 2)).mp (hd.trans_lt hq)
    nlinarith only [hk,ha.1.1]
  have h₁ := sub_nonneg.mpr ha.1.2
  have h₂ := ha.1.1
  have hl : loss air 1 (lo b^4) ≤ 0.00128 := by
    rw [loss_formula air le_rfl hp.le,J_base,show air.mu = 0 from rfl]
    simp only [zero_div,zero_mul,sub_zero,one_pow,mul_one]
    calc
      _ ≤ (1-0.875)^3 * (1/(2*(0.875:ℝ)^2)) := by gcongr
      _ ≤ _ := by norm_num
  have hr : heatRate (gasWaves b edge) = (gasShock b edge).heat := by
    simp [heatRate,gasWaves,gasContact,contact]
  rw [hr]
  exact ⟨(gas_valid b edge).2.1,(mul_le_mul hs.le hl
    (dissipates air (by norm_num [air]) le_rfl hp).le (by norm_num)).trans (by norm_num)⟩

theorem thin_correction (b : Branch) :
    thinHeat b - emitted b ∈ Icc (-0.00064) 0.00128 := by
  have he : heatRate (pattern b edge) = (back b).heat + heatRate (solidWaves b) := by
    simp [pattern,solidWaves,heatRate,surface,contact]
  have ht : thinHeat b - emitted b =
      (1-hit b)*(heatRate (gasWaves b edge) - (back b).heat) := by
    rw [thinHeat,← mechanical_rate b edge,he]
    ring
  rw [ht]
  have hw : (back b).heat ∈ Ioc 0 0.00128 := water_output b
  obtain ⟨h₀,h₁⟩ := (arrival b).1
  obtain ⟨hl,hr⟩ := gas_output b
  have hv : 0 ≤ 1-hit b := by linarith only [h₁]
  constructor
  · linarith only [h₀,mul_le_mul_of_nonneg_left
      (show -0.00128 ≤ heatRate (gasWaves b edge) - (back b).heat by
        linarith only [hl,hw.2]) hv]
  · linarith only [h₀,mul_le_mul_of_nonneg_left
      (show heatRate (gasWaves b edge) - (back b).heat ≤ 0.00256 by
        linarith only [hr,hw.1]) hv]

theorem thin_drop {y : ℝ} (hy : y ∈ Icc 0.6 0.601) :
    0.006 < thinHeat direct - thinHeat (split y hy) := by
  linarith only [emission_drop hy,(thin_correction direct).1,(thin_correction (split y hy)).2]

end Kasumi.Release
end
#print axioms Kasumi.Release.mechanical_rate
#print axioms Kasumi.Release.gas_output
#print axioms Kasumi.Release.thin_correction
#print axioms Kasumi.Release.thin_drop
