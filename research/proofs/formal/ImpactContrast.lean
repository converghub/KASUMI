import ImpactRatio

/-! Turn the response minor into a pressure-only estimate. It uses
the observed separation in one experiment, without assuming that the
two readings of the other experiment are separated. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

variable {o : Shot} {a b : Fluid} {L R : Load} {x y : ℝ}
  (ha : Fits o a) (hb : Fits o b) (hs : L.Z o.d < o.Z) (ht : R.Z o.d < o.Z)

theorem release_identity (o : Shot) (L : Load) (a : Fluid) (x : ℝ) :
    (incident o a).residual L x = L.v x - response o a x := by
  rw [Incident.residual,response,show (incident o a).d = o.d from rfl]
  ring

include ha hs in
theorem at_signal :
    0 < liftSpeed o a (signal o L a) ∧
      liftSpeed o a (signal o L a) ≤ softMismatch o L := by
  have hx := ((incident o a).star_pos L).le
  have hd := soft_rise ha hs
  refine ⟨liftSpeed_pos ha hx hd,?_⟩
  rw [liftSpeed,signal,←(transmitted L hx).mp rfl]
  exact sub_le_sub (L.strict.monotoneOn hx o.rise.le hd.le) le_rfl

include ha in
theorem release_absolute (hx : x ∈ Icc (softFloor o L) o.d)
    (hy : y ∈ Icc (softFloor o L) o.d) :
    |(incident o a).residual L y - (incident o a).residual L x| ≤
      softSlope o L * |y-x| := by
  have hp := (floor_pos o L).le
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr
      ((incident o a).strict L |>.monotoneOn (hp.trans hx.1) (hp.trans hy.1) h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact release_slope ha hx.1 h hy.2
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
      ((incident o a).strict L |>.monotoneOn (hp.trans hy.1) (hp.trans hx.1) h)),
      abs_sub_comm y,abs_of_nonneg (sub_nonneg.mpr h)]
  exact release_slope ha hy.1 h hx.2

include ha hb hs in
theorem lift_noise :
    |liftSpeed o b (signal o L a) - liftSpeed o a (signal o L a)| ≤
      softSlope o L * |signal o L b - signal o L a| := by
  have he := release_absolute hb ⟨soft_floor ha hs,(soft_rise ha hs).le⟩
    ⟨soft_floor hb hs,(soft_rise hb hs).le⟩
  rw [Incident.star_eq,release_identity,
    (transmitted L ((incident o a).star_pos L).le).mp rfl,zero_sub,abs_neg,abs_sub_comm] at he
  rw [liftSpeed,liftSpeed,sub_sub_sub_cancel_right]
  exact he

lemma bound_minor {p q r s u v C D : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : p ≤ C)
    (hd : q ≤ D) (hr : |r-p| ≤ u) (hs' : |s-q| ≤ v) :
    r*q-s*p ≤ D*u+C*v := by
  have h₁ := mul_le_mul (abs_le.mp hr).2 hd hq ((abs_nonneg _).trans hr)
  have h₂ := mul_le_mul (show q-s ≤ v by linarith only [(abs_le.mp hs').1]) hc hp ((abs_nonneg _).trans hs')
  linarith only [h₁,h₂]

def tolerance (o : Shot) (L R : Load) (x y : ℝ) :=
  softMismatch o R * (softSlope o L * x) + softMismatch o L * (softSlope o R * y)

include ha hb hs ht in
theorem contrast_direct (hab : a.g.γ < b.g.γ) (hxy : signal o L a ≤ signal o R a) :
    minorScale o * (b.g.γ-a.g.γ) * (o.d-signal o R a) * (signal o R a-signal o L a) *
      (o.d-signal o L a) ≤
        tolerance o L R |signal o L b-signal o L a| |signal o R b-signal o R a| := by
  obtain ⟨hp,hc⟩ := at_signal ha hs
  obtain ⟨hq,hd⟩ := at_signal ha ht
  exact (pressure_minor ha hb hab ((incident o a).star_pos L).le (soft_rise ha ht).le hxy).trans
    (bound_minor hp.le hq.le hc hd (lift_noise ha hb hs) (lift_noise ha hb ht))

include ha hb hs ht in
theorem contrast_data (hxy : signal o L a ≤ signal o R a) :
    minorScale o * |b.g.γ-a.g.γ| * (o.d-signal o R a) * (signal o R a-signal o L a) *
      (o.d-signal o L a) ≤
        tolerance o L R |signal o L b-signal o L a| |signal o R b-signal o R a| := by
  rcases lt_trichotomy a.g.γ b.g.γ with hab|hab|hab
  · rw [abs_of_pos (sub_pos.mpr hab)]
    exact contrast_direct ha hb hs ht hab hxy
  · obtain rfl := Fits.unique ha hb hab
    simp [tolerance]
  rw [abs_sub_comm,abs_of_pos (sub_pos.mpr hab)]
  obtain ⟨hp,hc⟩ := at_signal ha hs
  obtain ⟨hq,hd⟩ := at_signal ha ht
  refine (pressure_minor hb ha hab ((incident o a).star_pos L).le (soft_rise ha ht).le hxy).trans ?_
  rw [mul_comm (liftSpeed o a _),mul_comm (liftSpeed o a _),tolerance,add_comm]
  exact bound_minor hq.le hp.le hd hc (lift_noise ha hb ht) (lift_noise ha hb hs)

def gapBound (o : Shot) (L : Load) := softMismatch o L / softSlope o L
def pairGain (o : Shot) (L R : Load) (δ : ℝ) :=
  minorScale o * gapBound o R * δ * gapBound o L

include hs in
theorem gap_pos : 0 < gapBound o L := div_pos (mismatch_pos hs) (slope_pos o L)

include ha hs in
theorem gap_le : gapBound o L ≤ o.d-signal o L a := by
  rw [gapBound,div_le_iff₀ (slope_pos o L),mul_comm]
  exact soft_separation ha hs

include hs ht in
theorem pair_gain_pos (h : 0 < x) : 0 < pairGain o L R x :=
  mul_pos (mul_pos (mul_pos (minor_scale_pos o) (gap_pos ht)) h) (gap_pos hs)

include ha hb hs ht in
theorem contrast_pair {δ : ℝ} (hp : 0 ≤ δ)
    (hxy : δ ≤ signal o R a - signal o L a) :
    pairGain o L R δ * |b.g.γ-a.g.γ| ≤
      tolerance o L R |signal o L b-signal o L a| |signal o R b-signal o R a| := by
  have hm := mul_nonneg (minor_scale_pos o).le (abs_nonneg (b.g.γ-a.g.γ))
  have hw := mul_le_mul_of_nonneg_left (gap_le ha ht) hm
  have hn := mul_nonneg hm (sub_nonneg.mpr (soft_rise ha ht).le)
  have hu := mul_le_mul hw hxy hp hn
  have he := mul_le_mul hu (gap_le ha hs) (gap_pos hs).le (mul_nonneg hn (hp.trans hxy))
  refine le_trans ?_ (he.trans (contrast_data ha hb hs ht (sub_nonneg.mp (hp.trans hxy))))
  rw [pairGain]
  exact le_of_eq (by ring)

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.release_identity
#print axioms Kasumi.Impact.Echo.at_signal
#print axioms Kasumi.Impact.Echo.release_absolute
#print axioms Kasumi.Impact.Echo.lift_noise
#print axioms Kasumi.Impact.Echo.bound_minor
#print axioms Kasumi.Impact.Echo.contrast_direct
#print axioms Kasumi.Impact.Echo.contrast_data
#print axioms Kasumi.Impact.Echo.gap_pos
#print axioms Kasumi.Impact.Echo.gap_le
#print axioms Kasumi.Impact.Echo.pair_gain_pos
#print axioms Kasumi.Impact.Echo.contrast_pair
