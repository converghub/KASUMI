import ImpactCylinderRimLimit

/-! The limiting response of the three profiles. The equalities at the
two medians are the reason each shear contribution is exactly halved. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface


open scoped Topology

variable (c : Rim.Arc) {p x y z t : ℝ} {F : ℕ → ℝ → ℝ}

theorem signal_limit (hp : 0 < p) (h : Pattern F x y z t) (m : Channels) :
    Tendsto (fun n => lensForm c (cutLens hp h n) m) atTop
      (𝓝 (rawTotal m + p*((x*cutLow + y*(1-cutLow) + z*(cutHigh-1) + t*(2-cutHigh))/2*m 1 +
        (x+y)/2*m 2 + (z+t)/2*m 3))) := by
  obtain ⟨hs,h₁,h₂,h₃,h₄⟩ := h.2.2
  have hL := cut_join hp h cut_intervals.1 h₁ h₂
  have hR := cut_join hp h cut_intervals.2 h₃ h₄
  have h₀ := (hL 0).add (hR 0)
  have hl := hL 2
  have hr := hR 2
  norm_num [cut_low_cube,cut_high_cube] at h₀ hl hr
  have he (n : ℕ) : lensForm c (cutLens hp h n) m =
      m 0 + ((∫ u in (0:ℝ)..1, (cutLens hp h n).span u) +
        (∫ u in (1:ℝ)..2, (cutLens hp h n).span u))/2 * m 1 +
        3*(∫ u in (0:ℝ)..1, (cutLens hp h n).span u * u^2) * m 2 +
        3/7*(∫ u in (1:ℝ)..2, (cutLens hp h n).span u * u^2) * m 3 + m 4 := by
    have hc := (cutLens hp h n).smooth.continuous
    have hg : (cutLens hp h n).span 1 = 1 := by simp [cutLens,hs]
    simp only [lensForm,LinearMap.coe_mk,AddHom.coe_mk,zeroth_band,lower_band,upper_band,hg,one_mul,
      intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
        (hc.intervalIntegrable 1 2)]
  simp only [he]
  convert ((((tendsto_const_nhds (x:=m 0)).add ((h₀.div_const 2).mul_const (m 1))).add
    ((hl.const_mul 3).mul_const (m 2))).add
      ((hr.const_mul (3/7)).mul_const (m 3))).add_const (m 4) using 2
  unfold rawTotal
  ring

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.signal_limit
