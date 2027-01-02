import medium_wave_face

/-! Inverse observation of a transmitted vorticity component.
The component upstream must be resolved away from zero. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Wave
open Reaction Material Set

variable {r : ℝ}

theorem gain_ratio (U : ℝ) (hr : 0 < r) {F : Profile} (hF : ContDiff ℝ 1 F)
    (t y z : ℝ) (hn : vorticityZ (incidentField U r F) t ((U-mach r)*t) y z ≠ 0) :
    vorticityZ (transmittedField U r hr F) t ((U-mach r)*t) y z /
      vorticityZ (incidentField U r F) t ((U-mach r)*t) y z = compression r :=
  (div_eq_iff hn).mpr (vorticity_jump U hr hF t y z).2

theorem gain_inverse (hr : 0 < r) :
    (mach r)^2 = 2*compression r/(3-compression r) ∧
      push r = 2*(compression r-1)/(3-compression r) ∧
      (Reaction.heat r)^2 = (compression r-1)^6/(2*compression r*(3-compression r)^3) ∧
      Sweep.reversible r = mach r*(compression r-1)/2 := by
  obtain ⟨h1,h3⟩ := compression_range hr
  have hc : 0 < compression r := zero_lt_one.trans h1
  have hd := sub_pos.mpr h3
  have hm : 0 < mach r := zero_lt_one.trans (mach_strict hr)
  have hM : (mach r)^2 = 2*compression r/(3-compression r) := by
    rw [eq_div_iff hd.ne',compression]
    field_simp
    ring
  have hP : push r = 2*(compression r-1)/(3-compression r) := by
    have he : push r = (2*(mach r)^2-2)/3 := by
      rw [push,max_eq_left hr.le]
      linarith only [mach_eq r]
    rw [he,hM]
    field_simp
    ring
  have he : Reaction.heat r * mach r = (push r)^2*(compression r-1)/4 := by
    rw [Reaction.heat,push,max_eq_left hr.le,compression]
    field_simp
    ring
  refine ⟨hM,hP,?_,by rw [Sweep.reversible,max_eq_left hr.le,compression]⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 hm.ne')
  rw [← mul_pow,he,hP,hM]
  field_simp
  ring

theorem gain_mono {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) (hb : b < 3) :
    2*a/(3-a) ≤ 2*b/(3-b) ∧
      (a-1)^6/(2*a*(3-a)^3) ≤ (b-1)^6/(2*b*(3-b)^3) := by
  have hA := zero_lt_one.trans ha
  have hB := hA.trans_le hab
  have h₁ := sub_pos.mpr ha
  have h₄ := sub_pos.mpr (ha.trans_le hab)
  have h₂ := sub_pos.mpr hb
  have h₃ := sub_pos.mpr (hab.trans_lt hb)
  constructor
  · gcongr
  have hf (x : ℝ) (hx : 0 < x) (hc : x < 3) :
      (x-1)^6/(2*x*(3-x)^3) = (x-1)^5*((x-1)/x)/(2*(3-x)^3) := by
    have h := sub_pos.mpr hc
    field_simp
    ring
  have hh : (a-1)/a ≤ (b-1)/b := by
    rw [div_le_div_iff₀ hA hB]
    linarith only [hab]
  rw [hf a hA (hab.trans_lt hb),hf b hB hb]
  gcongr

theorem gain_interval (hr : 0 < r) (h : compression r ∈ Icc (199/100) (201/100)) :
    mach r ∈ Icc (19850/10000) (20151/10000) ∧
    Reaction.heat r ∈ Icc (4791/10000) (5217/10000) := by
  obtain ⟨hm,_,hq,_⟩ := gain_inverse hr
  obtain ⟨h₁,h₃⟩ := compression_range hr
  obtain ⟨lM,lQ⟩ := gain_mono (by norm_num) h.1 h₃
  obtain ⟨uM,uQ⟩ := gain_mono h₁ h.2 (by norm_num)
  have hm0 := zero_le_one.trans (mach_one hr.le)
  have hq0 := Reaction.heat_nonneg r
  refine ⟨⟨(sq_le_sq₀ (by norm_num) hm0).mp ?_,(sq_le_sq₀ hm0 (by norm_num)).mp ?_⟩,
    ⟨(sq_le_sq₀ (by norm_num) hq0).mp ?_,(sq_le_sq₀ hq0 (by norm_num)).mp ?_⟩⟩
  · rw [hm]
    exact le_trans (by norm_num) lM
  · rw [hm]
    exact le_trans uM (by norm_num)
  · rw [hq]
    exact le_trans (by norm_num) lQ
  · rw [hq]
    exact le_trans uQ (by norm_num)

end Kasumi.FreeBoundary.Medium.Wave
end
#print axioms Kasumi.FreeBoundary.Medium.Wave.gain_ratio
#print axioms Kasumi.FreeBoundary.Medium.Wave.gain_inverse
#print axioms Kasumi.FreeBoundary.Medium.Wave.gain_mono
#print axioms Kasumi.FreeBoundary.Medium.Wave.gain_interval
