import ImpactSweep
import ImpactSoftForwardKernel

/-! A mixed increment controls the variation of the pressure response
as the gas and the receiver change simultaneously. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

variable {o : Shot} {L : Load} {a b : Fluid} {k x y : ℝ}

theorem sweep_move (ha : Fits o a) (h : narrow o L) (hk : k ∈ Icc (1:ℝ) (3/2)) :
    signal o L a ≤ swept o L a k ∧ swept o L a k - signal o L a ≤ 2*o.d*(k-1) := by
  let R := sweep L k
  let v := signal o L a
  let w := swept o L a k
  have hv : 0 ≤ v := ((incident o a).star_pos L).le
  have hd : w ≤ o.d := (soft_rise ha (sweep_soft h hk)).le
  have hn : 0 ≤ k-1 := sub_nonneg.mpr hk.1
  have he : (incident o a).residual R v = -((k-1)*R.v v) := by
    rw [release_identity,←(transmitted L hv).mp rfl,←sweep_v L hk.1 hv]
    unfold R
    ring
  have hp := mul_nonneg hn (R.nonneg hv)
  have hm : v ≤ w := ((incident o a).compare_low R hv).mpr (he.trans_le (neg_nonpos.mpr hp))
  refine ⟨hm,?_⟩
  have hl := ((incident o a).velocity_error R hv)
  rw [he,abs_neg,abs_of_nonneg hp,abs_sub_comm] at hl
  have hj := R.secant hv hm
  have h₁ := mul_le_mul_of_nonneg_left
    (R.strict.monotoneOn hv o.rise.le (hm.trans hd)) hn
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left (R.Z_mono hd) zero_le_two)
    ((le_abs_self _).trans (hl.trans h₁))
    (sub_nonneg.mpr (R.strict.monotoneOn hv (hv.trans hm) hm))
    (mul_pos zero_lt_two (R.Z_pos o.rise.le)).le
  refine hj.trans (h₂.trans_eq ?_)
  calc 2 * R.Z o.d * ((k - 1) * R.v o.d)
      = 2 * (R.Z o.d * R.v o.d) * (k-1) := by ring
    _ = _ := by rw [R.Zv o.rise.le]

theorem mixed_speed {a b h l r u : ℝ} (p : Range a b h)
    (hl : -h ≤ l) (hr : r ≤ u) (hu : u < h) (ht : l ≤ r) :
    |(speed b h r-speed a h r)-(speed b h l-speed a h l)| ≤
      2*h/(h-u)^2 * (b-a) * (r-l) := by
  have d (t : ℝ) (he : t ∈ uIcc l r) :
      HasDerivAt (fun z => speed b h z-speed a h z) (density b h t-density a h t) t := by
    rw [uIcc_of_le ht] at he
    obtain ⟨ha,hb,_⟩ := domain p ⟨hl.trans he.1,he.2.trans (hr.trans hu.le)⟩
    exact (speed_deriv _ (p.first.trans p.order) hb).sub (speed_deriv _ p.first ha)
  obtain ⟨t,he,hv⟩ := mean_change d
  rw [uIcc_of_le ht] at he
  rw [hv,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht)]
  exact mul_le_mul_of_nonneg_right
    (soft_density_interval p ⟨hl.trans he.1,he.2.trans hr⟩ hu) (sub_nonneg.mpr ht)

def mixedFactor (o : Shot) (L : Load) :=
  scale o * (2*halfWidth o/(halfWidth o - coord o (softFloor o L))^2) / modulus o

theorem floor_coord (o : Shot) (L : Load) :
    coord o (softFloor o L) < halfWidth o :=
  sub_lt_self _ (div_pos (floor_pos o L) (modulus_pos o))

theorem mixed_pos (o : Shot) (L : Load) : 0 < mixedFactor o L :=
  div_pos (mul_pos (scale_pos o) (div_pos (mul_pos zero_lt_two (positive o))
    (sq_pos_of_pos (sub_pos.mpr (floor_coord o L))))) (modulus_pos o)

theorem mixed_response (ha : Fits o a) (hb : Fits o b) (h : a.g.γ < b.g.γ)
    (hx : softFloor o L ≤ x) (hy : y ≤ o.d) (hd : x ≤ y) :
    |(response o b y-response o a y)-(response o b x-response o a x)| ≤
      mixedFactor o L * (b.g.γ-a.g.γ) * (y-x) := by
  have hp := (floor_pos o L).le.trans hx
  have hq := hp.trans hd
  have hc {u v : ℝ} (e : u ≤ v) : coord o v ≤ coord o u :=
    sub_le_sub_left (div_le_div_of_nonneg_right e (modulus_pos o).le) _
  have hg := mixed_speed (shapes hb h) (in_domain o hq hy).1 (hc hx) (floor_coord o L) (hc hd)
  have hv : coord o x - coord o y = (y-x)/modulus o := by unfold coord; ring
  rw [hv] at hg
  have he := mul_le_mul_of_nonneg_left hg (scale_pos o).le
  nth_rw 1 [←abs_of_pos (scale_pos o)] at he
  rw [←abs_mul] at he
  rw [abs_sub_comm,rarefaction ha hp (hd.trans hy),rarefaction hb hp (hd.trans hy),
    rarefaction ha hq hy,rarefaction hb hq hy,mixedFactor]
  convert he using 1
  · congr 1
    ring
  ring

def crossCost (o : Shot) (L : Load) := mixedFactor o L * (2*o.d)
def noiseCost (o : Shot) (L : Load) := 2*o.Z*crossCost o L

theorem cross_pos (o : Shot) (L : Load) : 0 < crossCost o L :=
  mul_pos (mixed_pos o L) (mul_pos zero_lt_two o.rise)

theorem noise_pos (o : Shot) (L : Load) : 0 < noiseCost o L :=
  mul_pos (mul_pos zero_lt_two o.Z_pos) (cross_pos o L)

theorem sweep_change (ha : Fits o a) (hb : Fits o b) (h : narrow o L) (hk : k ∈ Icc (1:ℝ) (3/2))
    (hg : a.g.γ < b.g.γ) :
    |swept o L b k - swept o L a k| ≤
      2*o.Z*softSlope o L*|signal o L b-signal o L a| +
      noiseCost o L * (k-1) * (b.g.γ-a.g.γ) := by
  have u := narrow_soft h
  have v := sweep_soft h hk
  obtain ⟨hl,hr⟩ := sweep_move ha h hk
  have q := mixed_response ha hb hg (soft_floor ha u) (soft_rise ha v).le hl
  have e := q.trans (mul_le_mul_of_nonneg_left hr (mul_pos (mixed_pos o L) (sub_pos.mpr hg)).le)
  have i := lift_noise ha hb u
  rw [liftSpeed,liftSpeed,sub_sub_sub_cancel_right] at i
  have m := (abs_sub_le _ _ 0).trans (add_le_add e (show |_ - (0:ℝ)| ≤ softSlope o L * |signal o L b-signal o L a| by rw [sub_zero]; exact i))
  rw [sub_zero] at m
  refine (compare_pressure ha hb v).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left v.le zero_le_two) m (abs_nonneg _)
    (mul_pos zero_lt_two o.Z_pos).le).trans_eq ?_
  unfold noiseCost crossCost
  ring

theorem sweep_equal (ha : Fits o a) (hb : Fits o b) (h : narrow o L) (hk : k ∈ Icc (1:ℝ) (3/2))
    (hg : a.g.γ < b.g.γ) (he : signal o L a = signal o L b) :
    |swept o L b k - swept o L a k| ≤ noiseCost o L * (k-1) * (b.g.γ-a.g.γ) := by
  simpa only [he,sub_self,abs_zero,mul_zero,zero_add] using sweep_change ha hb h hk hg

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.sweep_move
#print axioms Kasumi.Impact.Echo.mixed_speed
#print axioms Kasumi.Impact.Echo.floor_coord
#print axioms Kasumi.Impact.Echo.mixed_pos
#print axioms Kasumi.Impact.Echo.mixed_response
#print axioms Kasumi.Impact.Echo.cross_pos
#print axioms Kasumi.Impact.Echo.noise_pos
#print axioms Kasumi.Impact.Echo.sweep_change
#print axioms Kasumi.Impact.Echo.sweep_equal
