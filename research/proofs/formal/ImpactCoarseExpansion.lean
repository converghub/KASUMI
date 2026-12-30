import ImpactCoarseVortex

/-! On a shrinking incident cell the total excess has a term linear
in width from normal compression and a cubic term from vorticity.
The latter uses the compressed material span, including both pieces
of the cell. A uniform error estimate controls even one-sided cuts. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge Film MeasureTheory Filter
open scoped Topology

def incidentCell (I : Incident) (B : Base) (t L R H : ℝ) :=
  box B (I.s*t - L*H) (I.s*t + R*H)

def materialSpan (I : Incident) (L R : ℝ) := I.a.r I.d * L + R

def residual (f : Frame) (I : Incident) (B : Base) (t L R H : ℝ) : ℝ :=
  let μ := incidentCell I B t L R H
  resolved f μ - thermalCell f μ - area B * jumpCost (compressionFront I) L R * H

def cubic (I : Incident) (B : Base) (L R Ω : ℝ) :=
  I.a.ρ * area B * Ω^2 * materialSpan I L R ^ 3 / 24

def fourth (I : Incident) (B : Base) (L R K : ℝ) :=
  I.a.ρ * area B * K * materialSpan I L R ^ 4 / 24

variable {L R H t K : ℝ} {B : Base} {I : Incident} {f : Frame}

theorem scaled_jump (D : Front) (hl : 0 ≤ L) (hr : 0 ≤ R) (s : ℝ) :
    jumpCost D (L*s) (R*s) = s * jumpCost D L R := by
  by_cases he : s = 0
  · simp [he,jumpCost]
  rcases (add_nonneg hl hr).eq_or_lt with hw|hw
  · obtain ⟨rfl,rfl⟩ := (add_eq_zero_iff_of_nonneg hl hr).mp hw.symm
    simp [jumpCost]
  have hp := cutMass_pos D hl hr hw
  have hm : cutMass D (L*s) (R*s) = cutMass D L R * s := by unfold cutMass; ring
  rw [jumpCost,hm,jumpCost]
  field_simp
  ring

theorem incident_residual {g : ℝ → ℝ} (hl : 0 ≤ L) (hr : 0 ≤ R) (hh : 0 ≤ H)
    (h : gasCell f B I g t (I.s*t-L*H) (I.s*t+R*H)) :
    residual f I B t L R H = variance f (incidentCell I B t L R H) 2 := by
  have hv := box_split_volume B (sub_le_self (I.s*t) (mul_nonneg hl hh))
    (le_add_of_nonneg_right (mul_nonneg hr hh))
  rw [residual,incidentCell,axial_cut h.moments h.cut h.middle,hv.1,hv.2,
    sub_sub_cancel,add_sub_cancel_left,mul_assoc L,mul_assoc R,scaled_jump _ hl hr]
  ring

theorem incident_span (I : Incident) (t : ℝ) (hl : 0 ≤ L) (hr : 0 ≤ R) (hh : 0 ≤ H) :
    transported I t (I.s*t+R*H) - transported I t (I.s*t-L*H) =
      materialSpan I L R * H := by
  have he := label_left (I := I) (t := t) (l := I.s*t) le_rfl
  rw [label_right le_rfl] at he
  rw [label_right (le_add_of_nonneg_right (mul_nonneg hr hh)),
    label_left (sub_le_self _ (mul_nonneg hl hh)),materialSpan]
  linear_combination he

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)

theorem incident_expansion (h : S.Oriented) (ht : t ∈ Set.Icc w.start 0)
    (hk : CurlSlope S.f (labelRange w t) K) (B : Base) (hl : 0 ≤ L) (hr : 0 ≤ R)
    (hh : 0 ≤ H) (ha : w.left ≤ S.gas.s*t-L*H) (hb : S.gas.s*t+R*H ≤ 0) :
    |residual (stateAt d w b i t) S.gas B t L R H -
      cubic S.gas B L R (incomingCurl S t) * H^3| ≤ fourth S.gas B L R K * H^4 := by
  have hc : gasCell (stateAt d w b i t) B S.gas S.f t (S.gas.s*t-L*H) (S.gas.s*t+R*H) :=
    layer_mono (gas_layer d w b i h ht) ((box_sub B).trans (slab_mono ha hb))
  have hu := vortex_remainder hc hk ha (sub_le_self _ (mul_nonneg hl hh))
    (le_add_of_nonneg_right (mul_nonneg hr hh)) hb
  dsimp only at hu
  rw [incident_span _ _ hl hr hh,mul_pow,mul_pow] at hu
  rw [incident_residual hl hr hh hc,incidentCell,cubic,fourth]
  convert hu using 1 <;> ring_nf

theorem small_cuts (S : Stack) (w : Window S) (ht : w.start < t) (he : t < 0) (L R : ℝ) :
    ∀ᶠ H in 𝓝[>] (0 : ℝ), 0 < H ∧ w.left < S.gas.s*t-L*H ∧ S.gas.s*t+R*H < 0 := by
  have hl := w.initial.trans_lt (mul_lt_mul_of_pos_left ht S.gas.speed_pos)
  have hr := mul_neg_of_pos_of_neg S.gas.speed_pos he
  have ha : Tendsto (fun H => S.gas.s*t-L*H) (𝓝[>] (0 : ℝ)) (𝓝 (S.gas.s*t)) := by
    simpa only [mul_zero,sub_zero] using
      ((show Continuous (fun H => S.gas.s*t-L*H) by fun_prop).continuousWithinAt.tendsto
        (s := Set.Ioi (0:ℝ)) (x := 0))
  have hb : Tendsto (fun H => S.gas.s*t+R*H) (𝓝[>] (0 : ℝ)) (𝓝 (S.gas.s*t)) := by
    simpa only [mul_zero,add_zero] using
      ((show Continuous (fun H => S.gas.s*t+R*H) by fun_prop).continuousWithinAt.tendsto
        (s := Set.Ioi (0:ℝ)) (x := 0))
  exact Eventually.and self_mem_nhdsWithin
    ((ha.eventually_const_lt hl).and (hb.eventually_lt_const hr))

theorem vortex_limit (h : S.Oriented) (ht : w.start < t) (he : t < 0)
    (B : Base) (hl : 0 ≤ L) (hr : 0 ≤ R) :
    Tendsto (fun H => residual (stateAt d w b i t) S.gas B t L R H / H^3)
      (𝓝[>] (0 : ℝ)) (𝓝 (cubic S.gas B L R (incomingCurl S t))) := by
  obtain ⟨K,hk⟩ := curl_slope S.smooth_f (transported S.gas t w.left) (transported S.gas t 0)
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hu : Tendsto (fun H => fourth S.gas B L R K * H) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using
      ((show Continuous (fun H => fourth S.gas B L R K * H) by fun_prop).continuousWithinAt.tendsto
        (s := Set.Ioi (0:ℝ)) (x := 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (fun _ => dist_nonneg)) ?_
  filter_upwards [small_cuts S w ht he L R] with H hp
  have hv := incident_expansion d w b i h ⟨ht.le,he.le⟩ hk B hl hr hp.1.le hp.2.1.le hp.2.2.le
  have hq : 0 < H^3 := pow_pos hp.1 _
  rw [Real.dist_eq,div_sub' hq.ne',mul_comm (H^3),abs_div,abs_of_pos hq,div_le_iff₀ hq]
  exact hv.trans_eq (by ring)

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.scaled_jump
#print axioms Kasumi.Impact.Coarse.incident_residual
#print axioms Kasumi.Impact.Coarse.incident_span
#print axioms Kasumi.Impact.Coarse.incident_expansion
#print axioms Kasumi.Impact.Coarse.small_cuts
#print axioms Kasumi.Impact.Coarse.vortex_limit
