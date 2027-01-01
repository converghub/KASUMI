import release_arrival
import release_decimal
import release_simple

/-! Rational enclosures for the moving surface at time one. The incoming
pressure determines the arrival time and bounds the two terms of the
matching equation. Two scalar signs then bound the outgoing gas speed. -/
noncomputable section
namespace Kasumi.Release
open Kasumi.Transmission Set

def gasSquare (r : ℝ) := (r^4 - 1)*(1 - 1/r^2)

theorem gas_size {r : ℝ} (hr : 1 ≤ r) : jump air 1 (r^4) = Real.sqrt (gasSquare r) := by
  have he : J air (r^4) = J water (r^4) := by
    have hp := one_le_pow₀ hr (n := 4)
    have ha := stretch_spec air hp
    have hw := stretch_spec water hp
    exact (falling air).injOn ha.1 hw.1 (ha.2.trans hw.2.symm)
  rw [jump,J_base,he,fluid_J hr,show air.rho = 1 from rfl,div_one]
  rfl

theorem impact_square (b : Branch) :
    hit b ^ 2 * (hi b ^ 4 + hi b ^ 2) = 1 := by
  have hp : 1 < contactP b := (post (bracket b)).2.1
  have hs := (rankine_hugoniot water le_rfl hp).1
  have h := water_speed_sq hp
  have he : J water (contactP b) = 1 / hi b ^ 2 := by
    rw [← (hi_spec b).2,fluid_J (hi_spec b).1.le]
  rw [he,one_div_one_div] at h
  rw [(hi_spec b).2,← h,hit]
  field_simp
  norm_num
  ring

theorem impact_bounds {b : Branch} {z₀ z₁ h₀ h₁ d₀ d₁ t₀ t₁ : ℝ}
    (hz : root b ∈ Icc z₀ z₁) (hz₀ : 0.6 ≤ z₀)
    (hh : 1 ≤ h₀) (hl : h₀^4 ≤ P z₁) (hu : P z₀ ≤ h₁^4) (hh₁ : 1 ≤ h₁)
    (hd : (2*d₀)^2 ≤ gasSquare h₀) (hd' : gasSquare h₁ ≤ (2*d₁)^2)
    (h₁' : 0 ≤ d₁) (ht : t₀^2*(h₁^4+h₁^2) ≤ 1)
    (ht' : 1 ≤ t₁^2*(h₀^4+h₀^2)) (ht₁ : 0 ≤ t₁) :
    hi b ∈ Icc h₀ h₁ ∧ -contactU b ∈ Icc d₀ d₁ ∧ hit b ∈ Icc t₀ t₁ := by
  have hp := hz₀.trans hz.1
  have hr := (hi_spec b).1.le
  have hq := zero_le_one.trans hr
  have ha : h₀ ≤ hi b := by
    apply le_of_not_gt
    intro e
    have he := pow_lt_pow_left₀ e hq (by norm_num : (4:ℕ) ≠ 0)
    rw [(hi_spec b).2,contactP] at he
    exact not_lt_of_ge (hl.trans (P_anti.antitoneOn hp (hp.trans hz.2) hz.2)) he
  have hb : hi b ≤ h₁ := by
    apply le_of_not_gt
    intro e
    have he := pow_lt_pow_left₀ e (zero_le_one.trans hh₁) (by norm_num : (4:ℕ) ≠ 0)
    rw [(hi_spec b).2,contactP] at he
    exact not_lt_of_ge ((P_anti.antitoneOn hz₀ hp hz.1).trans hu) he
  refine ⟨⟨ha,hb⟩,?_,?_⟩
  · have lo := air_curve.monotoneOn hh hr ha
    have up := air_curve.monotoneOn hr hh₁ hb
    have h : jump air 1 (hi b^4) = 2*(-contactU b) := by
      rw [(hi_spec b).2,contactP,gas_jump (post (bracket b)).2.1,contactU,neg_neg,
        ← water_jump (post (bracket b)).1]
    rw [gas_size hh,h] at lo
    rw [gas_size hh₁,h] at up
    exact ⟨by linarith only [lo,Real.le_sqrt_of_sq_le hd],
      by linarith only [up,Real.sqrt_le_iff.mpr ⟨by positivity,hd'⟩]⟩
  · have hn := zero_le_one.trans hh
    have he := impact_square b
    have hs : 0 < hit b := by linarith only [(arrival b).1.1]
    constructor
    · have hv : t₀^2*(hi b^4+hi b^2) ≤ t₀^2*(h₁^4+h₁^2) := by gcongr
      have hw := (hv.trans ht).trans_eq he.symm
      have hc := le_of_mul_le_mul_right hw (by positivity)
      nlinarith only [hc,hs]
    · have hv : t₁^2*(h₀^4+h₀^2) ≤ t₁^2*(hi b^4+hi b^2) := by gcongr
      have hw := he.trans_le (ht'.trans hv)
      have hc := le_of_mul_le_mul_right hw (by positivity)
      nlinarith only [hc,ht₁]

theorem gas_bounds {b : Branch} {h₀ h₁ d₀ d₁ r₀ r₁ u₀ u₁ i₀ i₁ : ℝ}
    (hh : hi b ∈ Icc h₀ h₁) (hd : -contactU b ∈ Icc d₀ d₁)
    (hr₀ : 1 ≤ r₀) (hr₁ : 1 ≤ r₁) (hl : r₀ ≤ h₀)
    (hn₀ : 0 ≤ i₀) (hn₁ : 0 ≤ u₁)
    (he₀ : u₀^2 ≤ gasSquare r₀) (he₁ : gasSquare r₁ ≤ u₁^2)
    (hf₀ : gasSquare r₀ ≤ i₀^2) (hf₁ : i₁^2 ≤ gasSquare r₁)
    (hs₀ : i₀ < d₀+1.414213562373*(h₀-r₀))
    (hs₁ : d₁+1.414213562374*(h₁-r₁) < i₁) :
    -surfaceU b ∈ Icc u₀ u₁ := by
  have hlow : 1.414213562373 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hupp : Real.sqrt 2 ≤ 1.414213562374 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have he := (lo_spec b).2
  have hm := (lo_spec b).1.1.le
  have h₀' : r₀ ≤ lo b := by
    apply le_of_not_gt
    intro hc
    have hv := gas_match_rises hm hr₀ hc
    rw [he,matchGas,gas_size hr₀,rhs] at hv
    have hw := mul_le_mul hlow (sub_le_sub_right hh.1 r₀) (sub_nonneg.mpr hl)
      (Real.sqrt_nonneg _)
    linarith only [hv,hd.1,hs₀,hw,Real.sqrt_le_iff.mpr ⟨hn₀,hf₀⟩]
  have h₁' : lo b ≤ r₁ := by
    apply le_of_not_gt
    intro hc
    have hv := gas_match_rises hr₁ hm hc
    rw [he,matchGas,gas_size hr₁,rhs] at hv
    have hw := mul_le_mul hupp (sub_le_sub_right hh.2 r₁)
      (sub_nonneg.mpr (hc.le.trans (lo_spec b).1.2.le)) (by norm_num)
    linarith only [hv,hd.2,hs₁,hw,Real.le_sqrt_of_sq_le hf₁]
  rw [surfaceU,neg_neg]
  have ha := air_curve.monotoneOn hr₀ hm h₀'
  have hb := air_curve.monotoneOn hm hr₁ h₁'
  rw [gas_size hr₀] at ha
  rw [gas_size hr₁] at hb
  exact ⟨(Real.le_sqrt_of_sq_le he₀).trans ha,hb.trans (Real.sqrt_le_iff.mpr ⟨hn₁,he₁⟩)⟩

theorem surface_enclosed {b : Branch} {t₀ t₁ u₀ u₁ x₀ x₁ : ℝ}
    (ht : hit b ∈ Icc t₀ t₁) (hu : -surfaceU b ∈ Icc u₀ u₁)
    (ht₁ : t₁ ≤ 1) (hu₁ : 0 ≤ u₁)
    (hl : x₀ ≤ -0.5-u₁*(1-t₀)) (hr : -0.5-u₀*(1-t₁) ≤ x₁) :
    surfaceAt b 1 ∈ Icc x₀ x₁ := by
  have hc := sub_nonneg.mpr (ht.2.trans ht₁)
  rw [surfaceAt,max_eq_left hc,edge]
  have hn := mul_le_mul hu.2 (sub_le_sub_left ht.1 1) hc hu₁
  have hp := mul_le_mul hu.1 (sub_le_sub_left ht.2 1) (sub_nonneg.mpr ht₁)
    (neg_nonneg.mpr (surface_goes_left b).le)
  exact ⟨by linarith only [hn,hl],by linarith only [hp,hr]⟩

theorem first_surface : surfaceAt (split 0.6 (by norm_num)) 1 ∈
    Icc (-0.5289680593) (-0.5289680591) := by
  let first := split 0.6 (by norm_num)
  have he : hi first ∈ Icc 1.04533397311915 1.04533397311916 ∧
      -contactU first ∈ Icc 0.06415918517758 0.06415918517762 ∧
      hit first ∈ Icc 0.6612855748798 0.6612855748799 := by
    apply impact_bounds first_decimal <;> norm_num [P,gasSquare]
  have hu : -surfaceU first ∈ Icc 0.085523547285 0.085523547569 := by
    apply gas_bounds (r₀ := 1.0302270875) (r₁ := 1.0302270876)
      (i₀ := 0.085523547286) (i₁ := 0.085523547568) he.1 he.2.1 <;> norm_num [gasSquare]
  apply surface_enclosed he.2.2 hu <;> norm_num

theorem surface_box : surfaceAt direct 1 ∈ Icc (-0.5289499103) (-0.5289499101) ∧
    surfaceAt (split 0.601 (by norm_num)) 1 ∈ Icc (-0.5289670637) (-0.5289670634) := by
  constructor
  · have he : hi direct ∈ Icc 1.04530883250848 1.04530883250849 ∧
        -contactU direct ∈ Icc 0.06412355353020 0.06412355353023 ∧
        hit direct ∈ Icc 0.6613097840427 0.6613097840429 := by
      apply impact_bounds direct_decimal <;> norm_num [P,gasSquare]
    have hu : -surfaceU direct ∈ Icc 0.085476074522 0.085476074806 := by
      apply gas_bounds (r₀ := 1.0302103199) (r₁ := 1.0302103200)
        (i₀ := 0.085476074523) (i₁ := 0.085476074805) he.1 he.2.1 <;> norm_num [gasSquare]
    apply surface_enclosed he.2.2 hu <;> norm_num
  · let last := split 0.601 (by norm_num)
    have he : hi last ∈ Icc 1.04533259397801 1.04533259397802 ∧
        -contactU last ∈ Icc 0.06415723052637 0.06415723052640 ∧
        hit last ∈ Icc 0.6612869028913 0.6612869028914 := by
      apply impact_bounds last_decimal <;> norm_num [P,gasSquare]
    have hu : -surfaceU last ∈ Icc 0.085520943127 0.085520943411 := by
      apply gas_bounds (r₀ := 1.0302261677) (r₁ := 1.0302261678)
        (i₀ := 0.085520943128) (i₁ := 0.085520943410) he.1 he.2.1 <;> norm_num [gasSquare]
    apply surface_enclosed he.2.2 hu <;> norm_num

theorem surface_gap {y : ℝ} (hy : y ∈ Icc 0.6 0.601) :
    0.000014 < surfaceAt direct 1 - surfaceAt (split y hy) 1 := by
  have he : split y hy ≤ split 0.601 (by norm_num) := hy.2
  have h := (surface_rises (t := 1) (by norm_num)).monotone he
  linarith only [h,surface_box.1.1,surface_box.2.2]

end Kasumi.Release
end
#print axioms Kasumi.Release.gas_size
#print axioms Kasumi.Release.impact_square
#print axioms Kasumi.Release.impact_bounds
#print axioms Kasumi.Release.gas_bounds
#print axioms Kasumi.Release.surface_enclosed
#print axioms Kasumi.Release.first_surface
#print axioms Kasumi.Release.surface_box
#print axioms Kasumi.Release.surface_gap
