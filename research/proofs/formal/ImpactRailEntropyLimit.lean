import ImpactRailEntropyFlux

/-! The largest adverse heat flux is approached in the negative-sign
stream as time decreases to zero. This gives one sharp speed bound on
every open time window starting at zero, including the equality case. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled Filter
open scoped Topology
open Film (sign)

theorem through_initial (d : Drive) :
    through d false 0 = d.ν * d.α^2 / 3 + (1 + d.ξ) * d.W^2 := by
  simp [through,sign,drift]

theorem through_bound (d : Drive) (i : Bool) {t : ℝ} (ht : 0 < t) :
    through d i t < through d false 0 := by
  have hd : drift d t < d.W :=
    mul_lt_of_lt_one_right d.drift (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hξ : 1 - sign i * d.ξ ≤ 1 + d.ξ := by
    cases i <;> simp [sign]
    linarith only [d.exchange]
  rw [through_initial,through]
  exact add_lt_add_left ((mul_le_mul_of_nonneg_right hξ (sq_nonneg (drift d t))).trans_lt
    (mul_lt_mul_of_pos_left ((sq_lt_sq₀ (drift_pos d t).le d.drift.le).mpr hd)
      (add_pos one_pos d.exchange))) _

variable (r : Rig)

def criticalSlip :=
  through r.d false 0 * (temperature (phase r true true) - temperature (phase r false true)) /
    (r.d.ν * r.d.α * temperature (phase r false true))

theorem downstream_temperature_order :
    temperature (phase r true true) ≤ temperature (phase r false true) ↔
      (r.material true).g.γ ≤ (r.material false).g.γ := by
  have hm : 0 < r.o.K - r.o.d/2 := by linarith only [r.o.d_lt,r.o.rise]
  change temperature ((r.material true).post r.o.d r.o.rise.le) ≤
    temperature ((r.material false).post r.o.d r.o.rise.le) ↔ _
  rw [←div_le_div_iff_of_pos_right r.o.warm,
    ←mul_le_mul_iff_of_pos_left (zero_lt_one.trans r.o.r_gt),←sub_le_sub_iff_right (1 : ℝ),
    (r.fits true).temperature_ratio,(r.fits false).temperature_ratio,
    div_le_div_iff_of_pos_left r.o.rise (r.material true).P_pos (r.material false).P_pos,
    ←(r.fits false).shift,←(r.fits true).shift,Shot.shift,Shot.shift,
    div_le_div_iff₀ (zero_lt_one.trans (r.material false).g.exponent)
      (zero_lt_one.trans (r.material true).g.exponent)]
  conv_rhs => rw [←mul_le_mul_iff_of_pos_left hm]
  constructor <;> intro h <;> linarith only [h]

theorem critical_slip_nonpos :
    criticalSlip r ≤ 0 ↔ (r.material true).g.γ ≤ (r.material false).g.γ := by
  rw [criticalSlip,div_le_iff₀ (mul_pos (mul_pos r.d.viscosity r.d.shear) (temperature_pos _)),
    zero_mul,←not_lt,mul_pos_iff_of_pos_left (through_pos _ _ _),not_lt,
    sub_nonpos,downstream_temperature_order]

theorem critical_slip_margin :
    criticalSlip r ≤ r.d.V ↔ 0 ≤ slipMargin r false true 0 := by
  rw [criticalSlip,slipMargin,sub_nonneg,
    div_le_iff₀ (mul_pos (mul_pos r.d.viscosity r.d.shear) (temperature_pos _))]
  ring_nf

theorem slip_entropy_above (hc : criticalSlip r ≤ r.d.V) (i j : Bool) (x : X)
    (ht : 0 < x 0) (hy : x 2 = 1) : 0 < slipEntropy r i j x := by
  cases j
  · exact upstream_slip_entropy r i x hy
  rcases le_or_gt (temperature (phase r true true)) (temperature (phase r false true)) with h|h
  · exact slip_entropy_ordered r i true x hy h
  rw [slip_margin_strict r i true x hy,slipMargin,sub_pos]
  exact (mul_lt_mul_of_pos_right (through_bound r.d i ht) (sub_pos.mpr h)).trans_le
    (sub_nonneg.mp ((critical_slip_margin r).mp hc))

theorem slip_entropy_below (hc : r.d.V < criticalSlip r) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x : X, x 0 = t → x 2 = 1 → slipEntropy r false true x < 0 := by
  have hn : slipMargin r false true 0 < 0 :=
    not_le.mp (mt (critical_slip_margin r).mpr (not_le.mpr hc))
  have h : Continuous (slipMargin r false true) := by
    unfold slipMargin through drift
    fun_prop
  have hs : ∀ᶠ t : ℝ in 𝓝 0, slipMargin r false true t < 0 :=
    h.continuousAt.eventually (eventually_lt_nhds hn)
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds] with t ht
  intro x hx hy
  rwa [←not_le,slip_margin_iff r false true x hy,hx,not_le]

/-- A single stream strictly downstream detects any failure. -/
theorem slip_limit_test {T : ℝ} (hT : 0 < T) :
    criticalSlip r ≤ r.d.V ↔ ∀ x : X, 0 < x 0 → x 0 < T → r.D * x 0 < x 1 →
      x 2 = 1 → 0 ≤ slipEntropy r false true x := by
  refine ⟨fun hc x ht _ _ hy => (slip_entropy_above r hc false true x ht hy).le,?_⟩
  intro he
  by_contra! hc
  obtain ⟨t,hn,ht⟩ := ((slip_entropy_below r hc).and (Ioo_mem_nhdsGT hT)).exists
  let x : X := ![t,r.D * t + 1,1,0]
  exact (not_le.mpr (hn x rfl rfl)) (he x ht.1 ht.2 (lt_add_of_pos_right _ one_pos) rfl)

theorem slip_entropy_window {T : ℝ} (hT : 0 < T) :
    (∀ (i j : Bool) (x : X), 0 < x 0 → x 0 < T → x 2 = 1 → 0 ≤ slipEntropy r i j x) ↔
      criticalSlip r ≤ r.d.V := by
  refine ⟨fun he => (slip_limit_test r hT).mpr (fun x ht h _ hy =>
    he false true x ht h hy),fun hc i j x ht _ hy => (slip_entropy_above r hc i j x ht hy).le⟩

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.through_initial
#print axioms Kasumi.Impact.Atlas.Rail.through_bound
#print axioms Kasumi.Impact.Atlas.Rail.downstream_temperature_order
#print axioms Kasumi.Impact.Atlas.Rail.critical_slip_nonpos
#print axioms Kasumi.Impact.Atlas.Rail.critical_slip_margin
#print axioms Kasumi.Impact.Atlas.Rail.slip_entropy_above
#print axioms Kasumi.Impact.Atlas.Rail.slip_entropy_below
#print axioms Kasumi.Impact.Atlas.Rail.slip_limit_test
#print axioms Kasumi.Impact.Atlas.Rail.slip_entropy_window
