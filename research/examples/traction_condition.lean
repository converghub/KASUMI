import traction_patch

/-! A pointwise necessary compatibility condition. Initial data specify a
velocity, not a trajectory. Neither an affine evolution nor motion without
acceleration is assumed. -/
noncomputable section
namespace Kasumi.FreeBoundary.Traction
open Coupled hiding elastic
open Set MeasureTheory Filter Metric
open scoped Topology

variable {m : Motion} {b : Body} {H : Vec → ℝ} {v : Vec → Vec} {c T : ℝ} {p : Vec}

theorem no_positive_flux (h : Launch m b c T) (hT : 0 < T)
    (hg : Patch b H p) (hH : ContDiff ℝ 1 H) (hv : ContDiff ℝ 1 v)
    (ht : ∀ y, trace (outer H v y) = 0) :
    contract (firstStress (m.vel 0) p) (outer H v p) ≤ 0 := by
  by_contra! hpos
  obtain ⟨k,hk,R,hR,hf⟩ := flux_positive h hH hv hpos
  obtain ⟨S,hS,hs⟩ := hg.side
  let r := min R S / 4
  have hr : 0 < r := by unfold r; positivity
  have hrR : 4*r ≤ R := by unfold r; linarith [min_le_left R S]
  have hrS : 4*r ≤ S := by unfold r; linarith [min_le_right R S]
  have hside : ∀ᵐ x ∂b.shear, x ∈ ball p (4*r) → H x ≤ 0 :=
    hs.mono fun _ hx hh => hx (ball_subset_ball hrS hh)
  obtain ⟨γ,hγ,d,hd,hcore⟩ := hg.thickness r hr
  obtain ⟨C,hC,hband⟩ := hg.mass
  obtain ⟨D,hD,hdrift⟩ := travel b h.smooth h.start hH
  let B := (2 + (b.rigidity : ℝ)) * C
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨e,he,he'⟩ := exists_between (show 0 < γ*k / (B*81*D) by positivity)
  have heq : B * 81 * D * e < γ * k := by
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp he'
  let w := fun y => cut p r hr y • v y
  have hw : ContDiff ℝ 1 w :=
    ((cut p r hr).contDiff (n := 1)).smul hv
  have htest := small_tests h hT hw he
  have hnear := close b h.smooth.continuous h.start hr
  have htime : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < T ∧ t < 1 ∧ t < R ∧
      D*t < d ∧ D*t < 1 := by
    have hD' : ContinuousAt (fun t : ℝ => D*t) 0 := by fun_prop
    rw [eventually_nhdsWithin_iff]
    filter_upwards [eventually_lt_nhds hT,eventually_lt_nhds (zero_lt_one' ℝ),
      eventually_lt_nhds hR,hD'.eventually_lt (continuousAt_const (y := d)) (by simpa using hd),
      hD'.eventually_lt (continuousAt_const (y := (1:ℝ))) (by simp)]
      with t h₁ h₂ h₃ h₄ h₅ ht0
    exact ⟨ht0,h₁,h₂,h₃,h₄,h₅⟩
  obtain ⟨t,⟨h0,htT,ht1,htR,htd,htD⟩,hn,a,ha,hacc,hel,hp⟩ :=
    (htime.and ((hnear.and htest).filter_mono nhdsWithin_le_nhds)).exists
  have hδ := mul_pos hD h0
  have hm := hdrift t ⟨h0,ht1.le⟩
  have hmain := cut_lower hδ hr hside (fun x hx y hy =>
    hf t ⟨h0,htR⟩ x (ball_subset_ball hrR hx) y (ball_subset_ball hrR hy)) (mul_pos hk h0) hn hm
  have hb := layer_estimate ha (h.momentum t ⟨h0.le,htT.le⟩) hH hw
    (local_tangent H v ht (cut p r hr)) hδ hm hacc hel hp (strip_meas hH p r (D*t)) hmain
  have hu := (band_total b (band H (D*t))).trans
    (mul_le_mul_of_nonneg_left (hband _ hδ htD.le) (by positivity))
  rw [← mul_assoc] at hu
  exact width_contradiction h0 hδ hk he rfl heq (hcore _ hδ htd.le) hu hb

theorem compatible (h : Launch m b c T) (hT : 0 < T)
    (hg : Patch b H p) (hH : ContDiff ℝ 1 H) (hv : ContDiff ℝ 1 v)
    (ht : ∀ y, trace (outer H v y) = 0) :
    contract (firstStress (m.vel 0) p) (outer H v p) = 0 := by
  apply le_antisymm (no_positive_flux h hT hg hH hv ht)
  have hh : ∀ y, trace (outer H (-v) y) = 0 := by
    intro y
    rw [trace_outer,Pi.neg_apply,map_neg,← trace_outer H v y,ht,neg_zero]
  have hn := no_positive_flux h hT hg hH hv.neg hh
  simpa only [contract,outer,Pi.neg_apply,neg_mul,mul_neg,Finset.sum_neg_distrib,
    neg_nonpos] using hn

/-- The initial stress rate sends the level normal to a parallel vector.
Every tangent vector at the chosen point may be tested. -/
theorem tangent_condition (h : Launch m b c T) (hT : 0 < T)
    (hg : Patch b H p) (hH : ContDiff ℝ 2 H) (w : Vec) (hw : fderiv ℝ H p w = 0) :
    contract (firstStress (m.vel 0) p) (outer H (fun _ => w) p) = 0 := by
  by_cases hn : fderiv ℝ H p = 0
  · simp [contract,outer,hn]
  obtain ⟨v,hv,he,ht⟩ := extend_tangent hH p w hw hn
  have hf := compatible h hT hg (hH.of_le (by norm_num)) hv ht
  simpa only [contract,outer,he] using hf

end Kasumi.FreeBoundary.Traction
end
#print axioms Kasumi.FreeBoundary.Traction.no_positive_flux
#print axioms Kasumi.FreeBoundary.Traction.compatible
#print axioms Kasumi.FreeBoundary.Traction.tangent_condition
