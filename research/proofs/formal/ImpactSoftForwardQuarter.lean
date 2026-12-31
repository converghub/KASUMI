import ImpactContrast

/-! A load test at one quarter of the incident rise. The threshold
uses half the guaranteed release speed there. The residual slope on
the remaining interval depends only on the observed shot. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set Real

def quarterLevel (o : Shot) := o.piston + scale o * (3*halfWidth o/8)
def quarterGate (o : Shot) (L : Load) := L.v (o.d/4) ≤ quarterLevel o
def quarterSlope (o : Shot) := 2*scale o/(o.d/4) + quarterLevel o/(o.d/4)
def quarterGain (o : Shot) := minorScale o * (o.d-o.d/4) / (2*(quarterSlope o)^3)

theorem quarter_test_pressure (o : Shot) : 0 < o.d/4 ∧ o.d/4 < o.d := by
  constructor <;> linarith only [o.rise]

theorem quarter_level_lt (o : Shot) : o.piston < quarterLevel o :=
  lt_add_of_pos_right _ (mul_pos (scale_pos o) (div_pos
    (mul_pos (by norm_num) (positive o)) (by norm_num)))

theorem quarter_slope_pos (o : Shot) : 0 < quarterSlope o :=
  add_pos (div_pos (mul_pos zero_lt_two (scale_pos o)) (quarter_test_pressure o).1)
    (div_pos ((piston_pos o).trans (quarter_level_lt o)) (quarter_test_pressure o).1)

theorem quarter_gain_pos (o : Shot) : 0 < quarterGain o :=
  div_pos (mul_pos (minor_scale_pos o) (sub_pos.mpr (quarter_test_pressure o).2))
    (mul_pos zero_lt_two (pow_pos (quarter_slope_pos o) 3))

variable {o : Shot} {L : Load} {a : Fluid} {x y : ℝ}

theorem quarter_gate_of_half (h : o.Z/2 ≤ L.Z o.d) : quarterGate o L :=
  ((impedance_test L h).trans (quarter_level_lt o)).le

theorem quarter_lift (ha : Fits o a) :
    2 * (quarterLevel o - o.piston) ≤ liftSpeed o a (o.d/4) := by
  let g := a.g.γ
  let h := halfWidth o
  let t := coord o (o.d/4)
  have hh : 0 < h := positive o
  have hg : 1 < g := a.g.exponent
  obtain ⟨c,hc,hu⟩ := exists_between ((lt_div_iff₀ hh).mpr (admissible ha))
  have p : Range g c h := ⟨hg,hc,hh,(lt_div_iff₀ hh).mp hu⟩
  obtain ⟨hx,hd⟩ := quarter_test_pressure o
  have ht : t ∈ Icc (-h) h := in_domain o hx.le hd.le
  have hs := weakInc ht.1 (f := fun z => speed g h z - z/2)
    (f' := fun z => density g h z - 1/2)
    (fun z hz => (speed_deriv h hg (at_pressure (regime ha) (hz.2.trans ht.2))).sub
      ((hasDerivAt_id' z).div_const 2))
    (fun _ hz => sub_nonneg.mpr (density_floor p ⟨hz.1.le,hz.2.le.trans ht.2⟩))
  have he : t = h/2 := by unfold t h coord halfWidth; ring
  dsimp only at hs
  rw [origin hg hh] at hs
  have hv : 2*(3*h/8) ≤ speed g h t := by linarith only [he,hs]
  rw [quarterLevel,liftSpeed,rarefaction ha hx.le hd.le,add_sub_cancel_left,add_sub_cancel_left,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left hv (scale_pos o).le

theorem quarter_load_increment (hq : quarterGate o L) (hx : o.d/4 ≤ x) (h : x ≤ y) :
    L.v y - L.v x ≤ quarterLevel o / (o.d/4) * (y-x) := by
  have hp := (quarter_test_pressure o).1
  have hx' := hp.le.trans hx
  have ht := sub_nonneg.mpr h
  calc
    _ ≤ y/L.Z y - x/L.Z y :=
      sub_le_sub_left (div_le_div_of_nonneg_left hx' (L.Z_pos hx') (L.Z_mono h)) _
    _ = (y-x)/L.Z y := (sub_div _ _ _).symm
    _ ≤ (y-x)/L.Z (o.d/4) :=
      div_le_div_of_nonneg_left ht (L.Z_pos hp.le) (L.Z_mono (hx.trans h))
    _ = L.v (o.d/4) / (o.d/4) * (y-x) := by
      rw [Load.v]
      have hz := L.Z_pos hp.le
      have hd := o.rise
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hq hp.le) ht

theorem quarter_residual (ha : Fits o a) (hq : quarterGate o L)
    (hx : o.d/4 ≤ x) (h : x ≤ y) (hy : y ≤ o.d) :
    (incident o a).residual L y - (incident o a).residual L x ≤ quarterSlope o * (y-x) := by
  have hq' := (quarter_test_pressure o).1
  have hp := hq'.le.trans hx
  have hk : (a.post o.d o.rise.le).c ≤ 2*scale o := by
    change (incident o a).post.c ≤ _
    rw [post_speed ha,mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ (scale_pos o).le
    exact Real.sqrt_le_iff.mpr ⟨zero_le_two,by linarith only [admissible ha]⟩
  have hP : o.d/4 ≤ a.g.γ * (a.P + x) :=
    (hx.trans (le_add_of_nonneg_left a.P_pos.le)).trans
      (le_mul_of_one_le_left (add_nonneg a.P_pos.le hp) a.g.exponent.le)
  have hv := (release_secant a o.rise.le hp h hy).trans
    (mul_le_mul_of_nonneg_right (div_le_div₀ (mul_nonneg zero_le_two (scale_pos o).le) hk
      hq' hP) (sub_nonneg.mpr h))
  have hl := quarter_load_increment hq hx h
  change (incident o a).post.curve _ - (incident o a).post.curve _ ≤ _ at hv
  simp only [Incident.residual,show (incident o a).d = o.d from rfl,quarterSlope,add_mul]
  linarith only [hv,hl]

theorem quarter_signal (ha : Fits o a) (hq : quarterGate o L) :
    o.d/4 < signal o L a := by
  obtain ⟨hx,hd⟩ := quarter_test_pressure o
  have hp := quarter_lift ha
  have hv := quarter_level_lt o
  unfold liftSpeed at hp
  unfold quarterGate at hq
  apply lt_of_not_ge
  intro h
  have he := ((incident o a).compare_high L hx.le).mp h
  rw [release_identity] at he
  linarith only [hp,hv,hq,he]

theorem quarter_lift_ceiling (ha : Fits o a) (hq : quarterGate o L) (hs : L.Z o.d < o.Z) :
    liftSpeed o a (o.d/4) ≤ 2*quarterSlope o * (signal o L a - o.d/4) := by
  have ht := quarter_residual ha hq le_rfl (quarter_signal ha hq).le (soft_rise ha hs).le
  unfold signal at ht ⊢
  rw [Incident.star_eq,release_identity] at ht
  have hl := quarter_lift ha
  unfold liftSpeed at hl ⊢
  unfold quarterGate at hq
  linarith only [ht,hl,hq]

theorem quarter_separation (ha : Fits o a) (hq : quarterGate o L) (hs : L.Z o.d < o.Z) :
    softMismatch o L ≤ quarterSlope o * (o.d - signal o L a) := by
  have q := quarter_residual ha hq (quarter_signal ha hq).le (soft_rise ha hs).le le_rfl
  unfold signal at q
  rw [Incident.star_eq,sub_zero,Incident.residual,show (incident o a).d = o.d from rfl,
    sub_self,Fluid.curve_zero,zero_add,show (incident o a).v = o.piston from ha.v] at q
  exact q

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.quarter_test_pressure
#print axioms Kasumi.Impact.Echo.quarter_level_lt
#print axioms Kasumi.Impact.Echo.quarter_slope_pos
#print axioms Kasumi.Impact.Echo.quarter_gain_pos
#print axioms Kasumi.Impact.Echo.quarter_gate_of_half
#print axioms Kasumi.Impact.Echo.quarter_lift
#print axioms Kasumi.Impact.Echo.quarter_load_increment
#print axioms Kasumi.Impact.Echo.quarter_residual
#print axioms Kasumi.Impact.Echo.quarter_signal
#print axioms Kasumi.Impact.Echo.quarter_lift_ceiling
#print axioms Kasumi.Impact.Echo.quarter_separation
