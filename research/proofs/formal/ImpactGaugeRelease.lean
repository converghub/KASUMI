import ImpactGaugePressure
import ImpactValley
import ImpactResolution

/-! At every **positive** release threshold, even zero base pressure leaves
a positive power base at the closed upper endpoint. Recover the quantitative
three-point inequality on the entire closed interval by moving all three
trial exponents into the physical range with the same affine contraction. -/
noncomputable section
namespace Kasumi.Impact.Gauge
open Echo Set Filter
open scoped Topology

variable {o : Shot} {L : Load} {x g a b c : ℝ}

theorem divided_exp : Continuous (dslope Real.exp 0) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl|h
  · exact continuousAt_dslope_same.mpr Real.differentiableAt_exp
  exact (continuousAt_dslope_of_ne h).mpr Real.continuous_exp.continuousAt

theorem trial_continuous (hx : 0 < x) (hg : g ∈ Icc 1 o.G) :
    ContinuousAt (trial o x) g := by
  rw [trial]
  split
  next hd =>
    have hz := (Real.sqrt_pos.mpr (impedance_positive hd hg.1)).ne'
    unfold compress
    exact continuousAt_const.sub (continuousAt_const.div
      (by unfold impedanceSq; fun_prop) hz)
  next =>
    have hp := (ref_positive o hg.1).ne'
    have hq := (zero_lt_one.trans_le hg.1).ne'
    have hr : ContinuousAt (ratio o x) g :=
      continuousAt_const.add ((continuousAt_id.mul continuousAt_const).div
        (by unfold ref; fun_prop) hp)
    have ht := hr.log (ratio_positive hx hg).ne'
    have hc : ContinuousAt (sound o) g := by unfold sound ref; fun_prop
    have he : ContinuousAt exponent g :=
      (continuousAt_id.sub continuousAt_const).div (continuousAt_const.mul continuousAt_id)
        (mul_ne_zero (by norm_num) hq)
    exact continuousAt_const.sub ((hc.mul (ht.div continuousAt_id hq)).mul
      (divided_exp.continuousAt.comp (ht.mul he)))

theorem margin_continuous (o : Shot) (L : Load) (hx : 0 < x) :
    ContinuousOn (margin o L x) (Icc 1 o.G) :=
  fun _ hg => ((trial_continuous hx hg).sub continuousAt_const).continuousWithinAt

theorem release_floor (L : Load) (hx : 0 < x) (hd : x ≤ o.d) (hg : g ∈ Icc 1 o.G) :
    o.piston - L.v x ≤ margin o L x g := by
  have h (t : ℝ) (ht : t ∈ Ioo 1 o.G) : o.piston - L.v x ≤ margin o L x t := by
    have hf := Shot.fits (o.open_allowed ht)
    have he : trial o x t = response o (o.material t (o.open_allowed ht)) x := trial_eq hf hx
    rw [margin,he]
    exact sub_le_sub_right (reduces hf hx.le hd) _
  have hc := margin_continuous o L hx
  rw [←closure_Ioo o.G_gt.ne] at hc hg
  exact le_on_closure (f := fun _ => o.piston - L.v x) h continuousOn_const hc hg

theorem physical_chord (L : Load) (hx : 0 < x) (hd : x ≤ o.d)
    (ha : a ∈ o.allowed) (hb : b ∈ o.allowed) (hc : c ∈ o.allowed)
    (hab : a < b) (hbc : b < c) :
    triple a b c * softFactor o * (o.d-x) ≤ chord a b c (margin o L x) := by
  have h := curved_response (Shot.fits ha) (Shot.fits hb) (Shot.fits hc) hab hbc hx.le hd
  rw [←trial_eq (Shot.fits ha) hx,←trial_eq (Shot.fits hb) hx,←trial_eq (Shot.fits hc) hx] at h
  change triple a b c * softFactor o * (o.d-x) ≤
    (c-b)*trial o x a + (b-a)*trial o x c - (c-a)*trial o x b at h
  unfold chord margin
  linarith only [h]

theorem blend_to (o : Shot) (a : ℝ) : Tendsto (o.blend a) (𝓝[<] 1) (𝓝 a) := by
  have h : Continuous (o.blend a) := by unfold Shot.blend; fun_prop
  simpa [Shot.blend] using (h.continuousWithinAt (s := Iio 1) (x := 1)).tendsto

theorem blend_order (o : Shot) {t : ℝ} (ht : 0 < t) (hab : a < b) :
    o.blend a t < o.blend b t := add_lt_add_right (mul_lt_mul_of_pos_left hab ht) _

/-- Strong convexity includes all contacting and limiting endpoints. -/
theorem release_chord (L : Load) (hx : 0 < x) (hd : x ≤ o.d)
    (ha : 1 ≤ a) (hb : b ∈ Icc a c) (hc : c ≤ o.G) :
    triple a b c * softFactor o * (o.d-x) ≤ chord a b c (margin o L x) := by
  rcases hb.1.eq_or_lt with h|hab
  · rw [h]
    simp [chord,triple]
  rcases hb.2.eq_or_lt with h|hbc
  · rw [h]
    simp [chord,triple]
  have ha' : a ∈ Icc 1 o.G := ⟨ha,(hab.trans hbc).le.trans hc⟩
  have hb' : b ∈ Icc 1 o.G := ⟨ha.trans hab.le,hbc.le.trans hc⟩
  have hc' : c ∈ Icc 1 o.G := ⟨ha.trans (hab.trans hbc).le,hc⟩
  have ta := blend_to o a
  have tb := blend_to o b
  have tc := blend_to o c
  have hm (z : ℝ) (hz : z ∈ Icc 1 o.G) :
      Tendsto (fun t => margin o L x (o.blend z t)) (𝓝[<] 1) (𝓝 (margin o L x z)) :=
    ((trial_continuous hx hz).sub (continuousAt_const (y := L.v x))).tendsto.comp (blend_to o z)
  have ht : Tendsto (fun t => triple (o.blend a t) (o.blend b t) (o.blend c t) *
      softFactor o * (o.d-x)) (𝓝[<] 1) (𝓝 (triple a b c * softFactor o * (o.d-x))) :=
    ((((tc.sub tb).mul (tb.sub ta)).mul (tc.sub ta)).mul tendsto_const_nhds).mul tendsto_const_nhds
  have hu : Tendsto (fun t => chord (o.blend a t) (o.blend b t) (o.blend c t) (margin o L x))
      (𝓝[<] 1) (𝓝 (chord a b c (margin o L x))) :=
    (((tc.sub tb).mul (hm a ha')).add ((tb.sub ta).mul (hm c hc'))).sub
      ((tc.sub ta).mul (hm b hb'))
  apply le_of_tendsto_of_tendsto ht hu
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from zero_lt_one)] with t ht'
  exact physical_chord L hx hd (o.blend_mem ha' ht') (o.blend_mem hb' ht') (o.blend_mem hc' ht')
    (blend_order o ht'.1 hab) (blend_order o ht'.1 hbc)

theorem release_convex (L : Load) (hx : 0 < x) (hd : x ≤ o.d)
    (ha : 1 ≤ a) (hb : b ∈ Icc a c) (hc : c ≤ o.G) :
    0 ≤ chord a b c (margin o L x) := by
  have ht : 0 ≤ triple a b c := mul_nonneg
    (mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hb.1)) (sub_nonneg.mpr (hb.1.trans hb.2))
  exact (mul_nonneg (mul_nonneg ht (factor_positive o).le) (sub_nonneg.mpr hd)).trans
    (release_chord L hx hd ha hb hc)

end Kasumi.Impact.Gauge
#print axioms Kasumi.Impact.Gauge.divided_exp
#print axioms Kasumi.Impact.Gauge.trial_continuous
#print axioms Kasumi.Impact.Gauge.margin_continuous
#print axioms Kasumi.Impact.Gauge.release_floor
#print axioms Kasumi.Impact.Gauge.physical_chord
#print axioms Kasumi.Impact.Gauge.blend_to
#print axioms Kasumi.Impact.Gauge.blend_order
#print axioms Kasumi.Impact.Gauge.release_chord
#print axioms Kasumi.Impact.Gauge.release_convex
