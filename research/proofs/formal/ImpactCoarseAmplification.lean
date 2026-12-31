import ImpactCoarseExpansion

/-! Three measurable caloric excesses at equal normal width.
Upstream and downstream cells are pure. The mixed cell maximizes
the linear term. Its cubic coefficient is the geometric mean of the
one-sided coefficients. An upstream zero curl needs no division. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge Film MeasureTheory Filter Real
open scoped Topology

def cellExcess (f : Frame) (I : Incident) (B : Base) (t L R H : ℝ) :=
  resolved f (incidentCell I B t L R H) - thermalCell f (incidentCell I B t L R H)

def optimum (I : Incident) (B : Base) (t : ℝ) (f : Frame) (H : ℝ) :=
  cellExcess f I B t (leftOpt (compressionFront I) 1) (rightOpt (compressionFront I) 1) H -
    area B * pressurePeak I.a I.d * H

def upstreamCoefficient (I : Incident) (B : Base) (Ω : ℝ) :=
  I.a.ρ * area B * Ω^2 / 24

theorem optimal_material (I : Incident) :
    materialSpan I (leftOpt (compressionFront I) 1) (rightOpt (compressionFront I) 1) =
      √(I.a.r I.d) := by
  have hs := root_pos (compressionFront I)
  unfold materialSpan leftOpt rightOpt
  rw [one_mul,one_mul,←mul_div_assoc,←add_div,div_eq_iff hs.ne']
  change I.a.r I.d * √I.a.ρ + √(I.a.ρ * I.a.r I.d) =
    √(I.a.r I.d) * (√(I.a.ρ * I.a.r I.d) + √I.a.ρ)
  rw [sqrt_mul I.a.density.le]
  linear_combination -√I.a.ρ * sq_sqrt (I.a.r_pos I.strong.le).le

theorem cubic_pre (I : Incident) (B : Base) (Ω : ℝ) :
    cubic I B 0 1 Ω = upstreamCoefficient I B Ω := by
  simp [cubic,materialSpan,upstreamCoefficient]

theorem cubic_post (I : Incident) (B : Base) (Ω : ℝ) :
    cubic I B 1 0 Ω = upstreamCoefficient I B Ω * (I.a.r I.d)^3 := by
  unfold cubic materialSpan upstreamCoefficient
  ring

theorem cubic_optimal (I : Incident) (B : Base) (Ω : ℝ) :
    cubic I B (leftOpt (compressionFront I) 1) (rightOpt (compressionFront I) 1) Ω =
      upstreamCoefficient I B Ω * (√(I.a.r I.d))^3 := by
  rw [cubic,optimal_material,upstreamCoefficient]
  ring

theorem geometric_mean (I : Incident) (B : Base) (Ω : ℝ) :
    (cubic I B (leftOpt (compressionFront I) 1) (rightOpt (compressionFront I) 1) Ω)^2 =
      cubic I B 0 1 Ω * cubic I B 1 0 Ω := by
  rw [cubic_optimal,cubic_pre,cubic_post,mul_pow,←pow_mul,mul_comm (3:ℕ),
    pow_mul,sq_sqrt (I.a.r_pos I.strong.le).le]
  ring

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) {t : ℝ}

theorem one_sided_limits (h : S.Oriented) (ht : w.start < t) (he : t < 0) (B : Base) :
    let F := stateAt d w b i t
    let c := upstreamCoefficient S.gas B (incomingCurl S t)
    Tendsto (fun H => cellExcess F S.gas B t 0 1 H / H^3) (𝓝[>] (0:ℝ)) (𝓝 c) ∧
    Tendsto (fun H => cellExcess F S.gas B t 1 0 H / H^3) (𝓝[>] (0:ℝ))
      (𝓝 (c * (S.gas.a.r S.gas.d)^3)) := by
  have hp := vortex_limit d w b i h ht he B (le_refl 0) zero_le_one
  have hq := vortex_limit d w b i h ht he B zero_le_one (le_refl 0)
  rw [cubic_pre] at hp
  rw [cubic_post] at hq
  simpa only [cellExcess,residual,jumpCost,mul_zero,zero_mul,zero_div,sub_zero] using And.intro hp hq

theorem optimal_limit (h : S.Oriented) (ht : w.start < t) (he : t < 0) (B : Base) :
    Tendsto (fun H => optimum S.gas B t (stateAt d w b i t) H / H^3) (𝓝[>] (0:ℝ))
      (𝓝 (upstreamCoefficient S.gas B (incomingCurl S t) * (√(S.gas.a.r S.gas.d))^3)) := by
  obtain ⟨hl,hr,_,_⟩ := optimal_split (compressionFront S.gas) 1 zero_lt_one
  have hp := vortex_limit d w b i h ht he B hl.le hr.le
  rw [cubic_optimal] at hp
  simpa only [residual,peak_attained _ zero_lt_one,mul_one,pressure_peak,cellExcess,optimum] using hp

theorem amplification (h : S.Oriented) (ht : w.start < t) (he : t < 0)
    {B : Base} (ha : 0 < area B) (hc : incomingCurl S t ≠ 0) :
    let F := stateAt d w b i t
    Tendsto (fun H => cellExcess F S.gas B t 1 0 H / cellExcess F S.gas B t 0 1 H)
      (𝓝[>] (0:ℝ)) (𝓝 ((S.gas.a.r S.gas.d)^3)) := by
  obtain ⟨hp,hq⟩ := one_sided_limits d w b i h ht he B
  have hu : 0 < upstreamCoefficient S.gas B (incomingCurl S t) :=
    div_pos (mul_pos (mul_pos S.gas.a.density ha) (sq_pos_of_ne_zero hc)) (by norm_num)
  have hv := hq.div hp hu.ne'
  rw [mul_div_cancel_left₀ _ hu.ne'] at hv
  apply hv.congr'
  filter_upwards [self_mem_nhdsWithin] with H hh
  exact div_div_div_cancel_right₀ (pow_ne_zero 3 (show 0 < H from hh).ne') _ _

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.optimal_material
#print axioms Kasumi.Impact.Coarse.cubic_pre
#print axioms Kasumi.Impact.Coarse.cubic_post
#print axioms Kasumi.Impact.Coarse.cubic_optimal
#print axioms Kasumi.Impact.Coarse.geometric_mean
#print axioms Kasumi.Impact.Coarse.one_sided_limits
#print axioms Kasumi.Impact.Coarse.optimal_limit
#print axioms Kasumi.Impact.Coarse.amplification
