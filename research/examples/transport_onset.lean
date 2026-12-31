import transport_limit

/-! Sharp exponent for zero-initial candidates under a uniform
bulk-row tolerance at zero regularization. With ε = τ³ the early
budget bound and a weighted excess estimate meet at time 4τ. This
gives distance at most 3τ²/4 from one fitted flow on the whole tube.
A smooth pulse preserving the initial data and every wall has full
row error at most τ³ and distance at least τ²/4 from every fitted
history. The exponent is sharp. The constants differ by a factor of three. -/

noncomputable section
namespace Kasumi.TransportOnset
open Set Coupled General

section Scale

open TransportBound TransportLimit

variable {β τ s t : ℝ} {a v y r : ℝ → ℝ}

/-- Natural preconditioner for the quadratic-onset clock. -/
def weight (s : ℝ) := 1 + (s^2)⁻¹

def ceiling (τ s : ℝ) := 3*τ^2/2 + τ^3*(s-s⁻¹)

theorem weight_rate (hs : 0 < s) : HasDerivAt weight (-2/s^3) s := by
  refine ((((hasDerivAt_id' s).pow 2).inv (by positivity)).const_add 1).congr_deriv ?_
  norm_num
  field_simp
  ring

theorem ceiling_rate (τ : ℝ) (hs : 0 < s) : HasDerivAt (ceiling τ) (τ^3*weight s) s := by
  have d := hasDerivAt_id' s
  refine (((d.sub (d.inv hs.ne')).const_mul (τ^3)).const_add (3*τ^2/2)).congr_deriv ?_
  unfold weight
  ring

theorem weight_pos (s : ℝ) : 0 < weight s := by unfold weight; positivity

theorem weight_ge (hs : 0 < s) (hu : s ≤ 1) : 2 ≤ weight s := by
  have k : s^2 ≤ 1 := (pow_le_pow_left₀ hs.le hu 2).trans_eq (one_pow _)
  have h : (1:ℝ) ≤ (s^2)⁻¹ := (one_le_inv₀ (by positivity)).mpr k
  unfold weight
  linarith only [h]

theorem ceiling_pos (hd : 0 < τ) (hs : 4*τ ≤ s) : 0 ≤ ceiling τ s := by
  have k := inv_anti₀ (by positivity : 0 < 4*τ) hs
  have e : τ^3*(4*τ)⁻¹ = τ^2/4 := by field_simp; ring
  unfold ceiling
  linarith only [mul_le_mul_of_nonneg_left k (pow_nonneg hd.le 3),e,sq_nonneg τ,
    mul_nonneg (pow_nonneg hd.le 3) ((show 0 ≤ 4*τ by positivity).trans hs)]

theorem ceiling_le (hd : 0 < τ) (hs : 0 < s) (hu : s ≤ 1) :
    ceiling τ s ≤ 3*τ^2/2 := by
  have k := (one_le_inv₀ hs).mpr hu
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (by positivity) (sub_nonpos.mpr (hu.trans k)))

theorem shape_gap {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    2*z*(Trigger.shape 0 x-z) ≤ x-z^2 := by
  have h := (shape_bounds x).2
  linarith only [mul_le_mul_of_nonneg_left h hz,Real.sq_sqrt hx,sq_nonneg (Real.sqrt x-z)]

theorem segment_barrier {f g : ℝ → ℝ} (ht : s ≤ t)
    (h : ∀ u ∈ Icc s t, HasDerivAt f (g u) u)
    (h0 : 0 ≤ f s) (hb : ∀ u ∈ Icc s t, f u < 0 → 0 ≤ g u) : 0 ≤ f t := by
  have mem (u) (hu : u ∈ Icc 0 (t-s)) : u+s ∈ Icc s t :=
    ⟨le_add_of_nonneg_left hu.1,add_le_of_le_sub_right hu.2⟩
  have d (u) (hu : u ∈ Icc 0 (t-s)) :
      HasDerivAt (fun x => f (x+s)) (g (u+s)) u := by
    refine ((h _ (mem u hu)).comp u ((hasDerivAt_id' u).add_const s)).congr_deriv ?_
    simp
  have k := barrier (sub_nonneg.mpr ht) d (by simpa) (fun u hu => hb _ (mem u hu))
  simpa using k

end Scale

section Trial

open TransportBound TransportLimit

variable {β τ s t : ℝ} {a v y r : ℝ → ℝ}

/-- The residual is measured in the original transfer variable. -/
structure Trial (β τ : ℝ) (a v y r : ℝ → ℝ) : Prop where
  small : τ ∈ Ioc (0:ℝ) (1/4)
  cap : β ≤ 1/4
  clock : Clock 1 a v
  flow : Trace 0 1 v y r
  zero : y 0 = 0
  error : ∀ t ∈ Icc (0:ℝ) 1, |r t| ≤ τ^3
  amp : ∀ t, a t = β*t^2/(1+t^2)
  speed : ∀ t, v t = β*(2*t)/(1+t^2)^2

namespace Trial
variable (p : Trial β τ a v y r)
include p

theorem frame (hs : s ∈ Icc (0:ℝ) 1) :
    Frame s a v y r (fun t => t*τ^3) (fun _ => τ^3) (s*τ^3) := by
  have i : Icc 0 s ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hs.2
  have c := p.clock
  refine ⟨hs.1,⟨c.zero,fun t h => c.box t (i h),fun t h => c.speed t (i h),
    fun t h => c.da t (i h)⟩,fun t h => p.flow t (i h),
    ⟨by simp [p.zero],?_,fun t h => p.error t (i h)⟩,le_rfl⟩
  intro t _
  simpa only [one_mul] using (hasDerivAt_id' t).mul_const (τ^3)

theorem amp_bound (hs : s ∈ Icc (0:ℝ) 1) : a s ≤ 1/8 := by
  have h : s^2 ≤ 1 := (pow_le_pow_left₀ hs.1 hs.2 2).trans_eq (one_pow _)
  rw [p.amp,div_le_iff₀ (by positivity)]
  linarith only [h,mul_le_mul_of_nonneg_right p.cap (sq_nonneg s)]

theorem scaled_amp (hs : 0 < s) : weight s * a s = β := by
  rw [p.amp,weight]
  field_simp
  ring

theorem scaled_speed (hs : 0 < s) : weight s * v s = 2/s^3*a s := by
  rw [p.speed,p.amp,weight]
  field_simp
  ring

theorem first (hs : s ∈ Icc (0:ℝ) 1) (hc : s ≤ 4*τ) :
    y s - (a s)^2 ≤ 4*a s*τ^2 + 4*τ^4 := by
  have h := p.small.1
  have k := (p.frame hs).upper (right_mem_Icc.mpr hs.1)
  have e : Real.sqrt (s*τ^3) ≤ 2*τ^2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ τ^3)]
  have q := pow_le_pow_left₀ (add_nonneg (p.clock.box s hs).1 (Real.sqrt_nonneg _))
    (add_le_add (le_refl (a s)) e) 2
  linarith only [k,q]

theorem early (hs : s ∈ Icc (0:ℝ) 1) (hc : s ≤ 4*τ) :
    y s - (a s)^2 ≤ 3*τ^2/4 := by
  have k := pow_le_pow_left₀ p.small.1.le p.small.2 2
  linarith only [p.first hs hc,mul_le_mul_of_nonneg_right k (sq_nonneg τ),
    mul_le_mul_of_nonneg_right (p.amp_bound hs) (sq_nonneg τ)]

theorem initial_scale :
    weight (4*τ) * (y (4*τ) - (a (4*τ))^2) ≤ ceiling τ (4*τ) := by
  have h := p.small.1
  have k : 4*τ ∈ Icc (0:ℝ) 1 := ⟨by positivity,by linarith only [p.small.2]⟩
  have e := mul_le_mul_of_nonneg_left (p.first k le_rfl) (weight_pos (4*τ)).le
  have q : weight (4*τ) * (4*τ^4) = 4*τ^4 + τ^2/4 := by
    unfold weight
    field_simp
    ring
  have c : ceiling τ (4*τ) = 5*τ^2/4 + 4*τ^4 := by
    unfold ceiling
    field_simp
    ring
  rw [c]
  linarith only [e,q,mul_le_mul_of_nonneg_right
    ((p.scaled_amp (show 0 < 4*τ by positivity)).le.trans p.cap) (sq_nonneg τ)]

end Trial

end Trial

section Weighted

open TransportBound TransportLimit

variable {β τ s t : ℝ} {a v y r : ℝ → ℝ}

/-- A differential inequality for the positive excess. The clock may
be identically zero, so division by its amplitude would be invalid. -/
theorem dissipation {u A V Y R : ℝ} (hu : 0 < u) (ha : 0 ≤ A) (hy : 0 ≤ Y)
    (hs : weight u*V = 2/u^3*A) (hr : R ≤ τ^3) :
    -2/u^3 * (Y-A^2) + weight u * (2*V*Trigger.shape 0 Y + R - 2*A*V)
      ≤ τ^3 * weight u := by
  have k := mul_le_mul_of_nonneg_left (shape_gap hy ha) (by positivity : 0 ≤ 2/u^3)
  have e := mul_le_mul_of_nonneg_left hr (weight_pos u).le
  rw [show weight u * (2*V*Trigger.shape 0 Y + R - 2*A*V) =
    2*(weight u*V)*(Trigger.shape 0 Y-A)+weight u*R by ring,hs,neg_div]
  linarith only [k,e]

namespace Trial
variable (p : Trial β τ a v y r)
include p

theorem late (ht : t ∈ Icc (0:ℝ) 1) (hc : 4*τ ≤ t) :
    y t - (a t)^2 ≤ 3*τ^2/4 := by
  let F := fun u => ceiling τ u - weight u * (y u - (a u)^2)
  let G := fun u => τ^3 * weight u -
    (-2/u^3 * (y u-(a u)^2) + weight u *
      (2*v u*Trigger.shape 0 (y u)+r u-2*a u*v u))
  have hτ := p.small.1
  have h0 (u) (hu : u ∈ Icc (4*τ) t) : 0 < u :=
    lt_of_lt_of_le (by positivity) hu.1
  have h1 (u) (hu : u ∈ Icc (4*τ) t) : u ∈ Icc (0:ℝ) 1 :=
    ⟨(h0 u hu).le,hu.2.trans ht.2⟩
  have d (u) (hu : u ∈ Icc (4*τ) t) : HasDerivAt F (G u) u := by
    have hs := h1 u hu
    have k := h0 u hu
    refine ((ceiling_rate τ k).sub ((weight_rate k).mul
      ((p.flow u hs).sub ((p.clock.da u hs).pow 2)))).congr_deriv ?_
    unfold G
    simp only [Nat.cast_ofNat, Nat.reduceSub,pow_one]
  have e (u) (hu : u ∈ Icc (4*τ) t) (hn : F u < 0) : 0 ≤ G u := by
    have k := h0 u hu
    have hs := h1 u hu
    have hy : 0 ≤ y u := by
      apply le_of_not_gt
      intro h
      have g := mul_nonpos_of_nonneg_of_nonpos (weight_pos u).le
        (sub_nonpos.mpr (h.le.trans (sq_nonneg (a u))))
      exact (not_le.mpr hn) (sub_nonneg.mpr (g.trans (ceiling_pos hτ hu.1)))
    exact sub_nonneg.mpr (dissipation k (p.clock.box u hs).1 hy
      (p.scaled_speed k) (abs_le.mp (p.error u hs)).2)
  have q := segment_barrier hc d (sub_nonneg.mpr p.initial_scale) e
  have z := h0 t (right_mem_Icc.mpr hc)
  have l := (sub_nonneg.mp q).trans (ceiling_le hτ z ht.2)
  apply le_of_mul_le_mul_left _ (weight_pos t)
  exact l.trans ((show 3*τ^2/2 = 2*(3*τ^2/4) by ring).trans_le
    (mul_le_mul_of_nonneg_right (weight_ge z ht.2) (by positivity)))

theorem excess (ht : t ∈ Icc (0:ℝ) 1) : y t - (a t)^2 ≤ 3*τ^2/4 :=
  (le_total t (4*τ)).elim (p.early ht) (p.late ht)

end Trial

end Weighted

section Refined

open TransportBound TransportLimit

variable {β τ s t : ℝ} {a v y r : ℝ → ℝ}

theorem small_cube (h : τ ∈ Ioc (0:ℝ) (1/4)) : τ^3 ≤ 1/16 :=
  (pow_le_pow_left₀ h.1.le h.2 3).trans (by norm_num)

theorem small_fourth (h : τ ∈ Ioc (0:ℝ) (1/4)) : τ^4 ≤ 1/16 :=
  (pow_le_pow_left₀ h.1.le h.2 4).trans (by norm_num)

theorem cube_scale (h : τ ≤ 1/4) : τ^3 ≤ τ^2/4 := by
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg τ)]

namespace Trial
variable (p : Trial β τ a v y r)
include p

/-- The smoothing scale is now τ². The residual budget used in the
backwards comparison remains τ³. -/
theorem shadow (hs : s ∈ Icc (0:ℝ) 1) :
    |y s - Evolve.start (a s - choose (τ^4) (a 1) (y 1))| ≤ 3*τ^2/4 := by
  have j := p.frame (right_mem_Icc.mpr zero_le_one)
  simp only [one_mul] at j
  have g := cube_scale p.small.2
  have h := (p.clock.box s hs).1
  rw [abs_sub_le_iff]
  constructor
  · rcases le_total (Real.sqrt (y 1)) (a 1) with e|e
    · have k := start_mono (sub_le_sub_left (choose_range (τ^4) (a 1) (y 1)).2 (a s))
      have l := (sub_le_sub_left k _).trans (j.high_gap (small_cube p.small) hs e)
      linarith only [l,g,sq_nonneg τ]
    have w := choose_range (τ^4) (a 1) (y 1)
    rw [delay,max_eq_right (sub_nonpos.mpr e)] at w
    rw [w.2.antisymm w.1,sub_zero,Evolve.start,max_eq_left h]
    exact p.excess hs
  have k := delay_cost (A := a 1) (x := y 1) (small_fourth p.small) h
  rw [show τ^4 = (τ^2)^2 by ring, Real.sqrt_sq (sq_nonneg _), ← pow_mul] at k
  linarith only [k,j.low_gap hs,g,mul_le_mul_of_nonneg_right
    (p.amp_bound hs) (sq_nonneg τ),sq_nonneg τ]

end Trial

end Refined

section Track

open TransportBound TransportLimit MeasureTheory

variable {b U Q τ ε R : ℝ} {w : Scalar} {x : X}

theorem shear_trial (b U Q : ℝ) (h : τ ∈ Ioc (0:ℝ) (1/4))
    (hw : ContDiff ℝ 1 w) (hi : w (arc b U x 0) = 0)
    (he : ∀ s ∈ Icc (0:ℝ) 1, |defect b U Q 0 w (arc b U x s)| ≤ τ^3) :
    Trial (Trigger.beta b U Q x) τ
      (Trigger.amp b U Q ∘ arc b U x) (Trigger.speed b U Q ∘ arc b U x)
      (w ∘ arc b U x) (defect b U Q 0 w ∘ arc b U x) := by
  refine ⟨h,(Trigger.beta_bounds _ _ _ _).2,arc_clock _ _ _ _ _,arc_trace _ _ _ _ _ hw _,
    hi,he,?_,?_⟩
  · intro t
    rw [Function.comp_apply,Trigger.amp,arc_time,arc,Trigger.beta_along]
  intro t
  rw [Function.comp_apply,Trigger.speed,arc_time,arc,Trigger.beta_along]

theorem line_error (b U Q : ℝ) (h : τ ∈ Ioc (0:ℝ) (1/4))
    (hw : ContDiff ℝ 1 w) (hi : w (arc b U x 0) = 0)
    (he : ∀ s ∈ Icc (0:ℝ) 1, |defect b U Q 0 w (arc b U x s)| ≤ τ^3)
    (hx : x 0 ∈ Icc (0:ℝ) 1) :
    |w x - project b U Q 1 (τ^4) w x| ≤ 3*τ^2/4 := by
  have k := (shear_trial b U Q h hw hi he).shadow hx
  simpa only [Function.comp_apply,arc_here,project,Ignition.wait,selector,endpoint_eq] using k
variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I] [DecidableEq I]
  {p : Flow C E I} {l h : I}

theorem full_slab (d : Carrier.Pair p l h b U) (hp : Solution p) (hz : p.geo.zone = univ)
    (hs : τ ∈ Ioc (0:ℝ) (1/4)) (hw : ContDiff ℝ 1 w)
    (hi : ∀ z : X, z 0 = 0 → w z = 0)
    (he : Carrier.Within (Ignition.trial p l h b U Q 0 w) (τ^3)) :
    Ignition.Fitted p l h b U Q 0 (project b U Q 1 (τ^4) w) ∧
    ∀ z : X, z 0 ∈ Icc (0:ℝ) 1 → |w z - project b U Q 1 (τ^4) w z| ≤ 3*τ^2/4 := by
  have k := (Ignition.defect_iff d hp hz hw Q 0 _).mp he
  exact ⟨Ignition.fit d hp (projected _ _ _ _ (pow_pos hs.1 4) hw),
    fun _ hx => line_error b U Q hs hw (hi _ (arc_time _ _ _ _)) (fun _ _ => k _) hx⟩

theorem in_tube (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hs : τ ∈ Ioc (0:ℝ) (1/4))
    (hw : ContDiff ℝ 1 w) (hi : ∀ z ∈ Trigger.tube b U Q, z 0 = 0 → w z = 0)
    (he : RowsOn (Ignition.trial p l h b U Q 0 w) (Trigger.tube b U Q) (τ^3)) :
    Ignition.Fitted p l h b U Q 0 (project b U Q 1 (τ^4) w) ∧
    ∀ z ∈ Trigger.tube b U Q, |w z - project b U Q 1 (τ^4) w z| ≤ 3*τ^2/4 := by
  have r := (tube_rows d hp hw (input b U Q 0 w) (input_cont _ _ _ _ hw.continuous) hz).mp he
  exact ⟨Ignition.fit d hp (projected _ _ _ _ (pow_pos hs.1 4) hw),
    fun _ hx => line_error b U Q hs hw
      (hi _ (inside hx (left_mem_Icc.mpr zero_le_one)) (arc_time _ _ _ _))
      (fun _ h => r _ (inside hx h)) hx.1⟩

/-- Uniform recovery of one fitted flow per candidate from exact
initial values and a tolerance on all bulk rows. -/
def Recovery (p : Flow C E I) (l h : I) (b U Q ε R : ℝ) :=
  ∀ w : Scalar, ContDiff ℝ 1 w →
    (∀ z ∈ Trigger.tube b U Q, z 0 = 0 → w z = 0) →
    RowsOn (Ignition.trial p l h b U Q 0 w) (Trigger.tube b U Q) ε →
    ∃ q, Ignition.Fitted p l h b U Q 0 q ∧
      ∀ᵐ z ∂volume.restrict (Trigger.tube b U Q), |w z-q z| ≤ R

theorem sufficient (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hs : τ ∈ Ioc (0:ℝ) (1/4))
    (hr : 3*τ^2/4 ≤ R) : Recovery p l h b U Q (τ^3) R := by
  intro w hw i e
  obtain ⟨fit,g⟩ := in_tube d hp hz hs hw i e
  refine ⟨_,fit,?_⟩
  filter_upwards [ae_restrict_mem (Trigger.tube_closed b U Q).measurableSet] with x hx
  exact (g x hx).trans hr

end Track

section Ramp

open TransportBound TransportLimit

variable {β τ s t : ℝ} {a v y r : ℝ → ℝ}

/-- The disturbance grows on a time scale τ and has height τ². -/
def ramp (τ t : ℝ) := τ^2*t^2/(τ^2+t^2)

def rise (τ t : ℝ) := 2*τ^4*t/(τ^2+t^2)^2

theorem ramp_rate (h : 0 < τ) (t : ℝ) : HasDerivAt (ramp τ) (rise τ t) t := by
  have d := (hasDerivAt_id' t).pow 2
  refine ((d.const_mul (τ^2)).div (d.const_add (τ^2)) (by positivity)).congr_deriv ?_
  unfold rise
  norm_num
  ring

theorem ramp_c1 (h : 0 < τ) : ContDiff ℝ 1 (ramp τ) := by
  have d : ContDiff ℝ 1 (fun s : ℝ => s^2) := contDiff_id.pow 2
  exact (contDiff_const.mul d).div (contDiff_const.add d)
    (fun _ => ne_of_gt (by positivity))

theorem ramp_bounds (h : 0 < τ) (t : ℝ) : 0 ≤ ramp τ t ∧ ramp τ t ≤ τ^2 := by
  unfold ramp
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith only [sq_nonneg (τ^2)]

theorem ramp_ceiling (h : 0 < τ) (t : ℝ) :
    2 * (t^2/4 + ramp τ t) * |rise τ t| ≤ τ^3 := by
  let q := τ * |t| / (τ^2+t^2)
  let f := t^2/(τ^2+t^2)
  have qn : 0 ≤ q := by unfold q; positivity
  have qu : q ≤ 1/2 := by
    unfold q
    rw [div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg (τ-|t|),sq_abs t]
  have fu : f ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith only [sq_nonneg τ])
  have e : 2*(t^2/4+ramp τ t)*|rise τ t| = τ^3*(q*f+4*q^3) := by
    rw [rise,abs_div,abs_mul,abs_of_pos (show 0 < 2*τ^4 by positivity),
      abs_of_nonneg (sq_nonneg (τ^2+t^2))]
    unfold q f ramp
    field_simp
    rw [mul_pow τ |t| 3,show |t|^3 = |t| * t^2 by rw [pow_succ,sq_abs,mul_comm]]
    ring
  rw [e]
  apply mul_le_of_le_one_right (by positivity)
  linarith only [mul_le_of_le_one_right qn fu,qu,pow_le_pow_left₀ qn qu 3]

theorem ramp_gain (h : τ ∈ Ioc (0:ℝ) (1/4)) :
    1/64 + τ^2/4 ≤ (1/8+ramp τ 1)^2 := by
  have hu := pow_le_pow_left₀ h.1.le h.2 2
  unfold ramp
  norm_num
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ τ^4 by positivity),
    sq_nonneg (τ^2)]

end Ramp

section Kick

open TransportBound TransportLimit MeasureTheory

variable {b U Q τ ε R : ℝ} {w : Scalar} {x : X}

def seed (b U Q τ : ℝ) (x : X) :=
  Trigger.amp b U Q x + 4*Trigger.beta b U Q x * ramp τ (x 0)

def kick (b U Q τ : ℝ) (x : X) := (seed b U Q τ x)^2

theorem seed_c1 (b U Q : ℝ) (hd : 0 < τ) : ContDiff ℝ 1 (seed b U Q τ) :=
  (Trigger.amp_c1 b U Q).add ((contDiff_const.mul (Trigger.beta_c1 b U Q)).mul
    ((ramp_c1 hd).comp (contDiff_apply ℝ ℝ (0:Slot))))

theorem kick_c1 (b U Q : ℝ) (hd : 0 < τ) : ContDiff ℝ 1 (kick b U Q τ) :=
  (seed_c1 b U Q hd).pow 2

theorem kick_zero (τ : ℝ) (hx : x 0 = 0 ∨ Trigger.wall b U Q x) :
    kick b U Q τ x = 0 := by
  rw [kick,seed,Trigger.amp_trace _ _ _ hx]
  rcases hx with h|h
  · simp [ramp,h]
  simp [Trigger.beta_wall b U Q h]

theorem seed_range (b U Q : ℝ) (hd : 0 < τ) (x : X) :
    0 ≤ seed b U Q τ x ∧ seed b U Q τ x ≤ Trigger.amp b U Q x + ramp τ (x 0) := by
  have g := (ramp_bounds hd (x 0)).1
  obtain ⟨hn,hu⟩ := Trigger.beta_bounds b U Q x
  have ha := (Trigger.amp_bounds b U Q x).1
  unfold seed
  exact ⟨by positivity,add_le_add le_rfl
    (mul_le_of_le_one_left g (by linarith only [hu]))⟩

theorem kick_range (b U Q : ℝ) (h : τ ∈ Ioc (0:ℝ) (1/4)) (x : X) :
    0 ≤ kick b U Q τ x ∧ kick b U Q τ x ≤ 1/4 := by
  obtain ⟨hs,he⟩ := seed_range b U Q h.1 x
  have e : seed b U Q τ x ≤ 1/2 := by
    linarith only [he,(ramp_bounds h.1 (x 0)).2,(Trigger.amp_bounds b U Q x).2,
      pow_le_pow_left₀ h.1.le h.2 2]
  exact ⟨sq_nonneg _,(pow_le_pow_left₀ hs e 2).trans (by norm_num)⟩

theorem seed_rate (b U Q : ℝ) (hd : 0 < τ) (x : X) :
    Carrier.rate b U (seed b U Q τ) x =
      Trigger.speed b U Q x + 4*Trigger.beta b U Q x * rise τ (x 0) := by
  have h := arc_value b U (seed_c1 b U Q hd) x (x 0)
  have g := (arc_value b U (Trigger.amp_c1 b U Q) x (x 0)).add
    ((ramp_rate hd (x 0)).const_mul (4*Trigger.beta b U Q x))
  have e : seed b U Q τ ∘ arc b U x =
      fun t => (Trigger.amp b U Q ∘ arc b U x) t + 4*Trigger.beta b U Q x * ramp τ t := by
    funext t
    rw [Function.comp_apply,seed,arc_time,Function.comp_apply,arc,Trigger.beta_along]
  rw [e,arc_here] at h
  rw [arc_here,show Carrier.rate b U (Trigger.amp b U Q) x = Trigger.speed b U Q x from
    Trigger.amp_rate b U Q x] at g
  exact h.unique g

theorem kick_defect (b U Q : ℝ) (h : τ ∈ Ioc (0:ℝ) (1/4)) (x : X) :
    defect b U Q 0 (kick b U Q τ) x = 2 * seed b U Q τ x *
      (4*Trigger.beta b U Q x * rise τ (x 0)) := by
  have k := arc_value b U (kick_c1 b U Q h.1) x (x 0)
  have g := (arc_value b U (seed_c1 b U Q h.1) x (x 0)).pow 2
  rw [arc_here] at k
  rw [arc_here,seed_rate b U Q h.1] at g
  obtain ⟨hn,hp⟩ := kick_range b U Q h x
  rw [TransportBound.defect,Pi.sub_apply,k.unique g,input_eq,active_root hn hp,kick,
    Real.sqrt_sq (seed_range b U Q h.1 x).1]
  simp only [Function.comp_apply,arc_here]
  ring

theorem kick_error (b U Q : ℝ) (h : τ ∈ Ioc (0:ℝ) (1/4)) (x : X) :
    |defect b U Q 0 (kick b U Q τ) x| ≤ τ^3 := by
  obtain ⟨hn,hu⟩ := Trigger.beta_bounds b U Q x
  obtain ⟨hs,he⟩ := seed_range b U Q h.1 x
  have e : Trigger.amp b U Q x ≤ (x 0)^2/4 := by
    rw [Trigger.amp,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (x 0)),sq_nonneg ((x 0)^2)]
  have k : 0 ≤ 4*Trigger.beta b U Q x := by positivity
  rw [kick_defect b U Q h,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*seed b U Q τ x),
    abs_mul,abs_of_nonneg k]
  refine le_trans ?_ (ramp_ceiling h.1 (x 0))
  apply mul_le_mul (mul_le_mul_of_nonneg_left (he.trans (add_le_add e le_rfl)) zero_le_two)
    (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hu])) (by positivity)
  have g := (ramp_bounds h.1 (x 0)).1
  positivity

theorem kick_terminal (b U Q : ℝ) (h : τ ∈ Ioc (0:ℝ) (1/4)) :
    1/64 + τ^2/4 ≤ kick b U Q τ (Trigger.terminal U Q) := by
  rw [kick,seed,Trigger.amp_center b U Q rfl rfl rfl rfl,
    Trigger.beta_center b U Q rfl rfl rfl rfl,show Trigger.terminal U Q 0 = 1 by rfl]
  norm_num
  exact ramp_gain h

end Kick

section Lower

open TransportBound TransportLimit MeasureTheory

variable {b U Q τ ε R : ℝ} {w : Scalar} {x : X}
variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I] [DecidableEq I]
  {p : Flow C E I} {l h : I}

theorem kick_within (d : Carrier.Pair p l h b U) (hp : Solution p) (Q : ℝ)
    (hs : τ ∈ Ioc (0:ℝ) (1/4)) :
    Carrier.Within (Ignition.trial p l h b U Q 0 (kick b U Q τ)) (τ^3) :=
  (Carrier.within_iff d hp (kick_c1 b U Q hs.1) _).mpr
    (fun _ => Filter.Eventually.of_forall (kick_error b U Q hs))

/-- The upper envelope for all fitted solutions follows locally from
the equations on the tube. No laws outside the tube enter this estimate. -/
theorem fitted_upper [Nonempty C] (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (fit : Ignition.Fitted p l h b U Q 0 w)
    (hx : x ∈ Trigger.tube b U Q) :
    w x ≤ (Trigger.amp b U Q x)^2 := by
  have cw := Carrier.recover_c1 d fit.solution
  have e := (Carrier.solution_iff d hp cw (input b U Q 0 w)).mp fit.solution
  have within := (Carrier.within_iff (ε:=0) d hp cw (input b U Q 0 w)).mpr
    (fun c => by filter_upwards [e c] with z h; rw [h,sub_self,abs_zero])
  have rows : RowsOn (Ignition.trial p l h b U Q 0 w) (Trigger.tube b U Q) 0 := by
    intro c
    filter_upwards [within c] with z h using (fun _ => h)
  have exactRows := (tube_rows d hp cw (input b U Q 0 w)
    (input_cont b U Q 0 cw.continuous) hz).mp rows
  have g : Frame 1 (Trigger.amp b U Q ∘ arc b U x) (Trigger.speed b U Q ∘ arc b U x)
      (w ∘ arc b U x) (defect b U Q 0 w ∘ arc b U x) 0 0 0 :=
    ⟨zero_le_one,arc_clock _ _ _ _ _,arc_trace _ _ _ _ _ cw _,
      ⟨by rw [Function.comp_apply,fit.initial _ (arc_time _ _ _ _),abs_zero]; exact le_rfl,
        fun t _ => hasDerivAt_const t _,fun _ ht => exactRows _ (inside hx ht)⟩,le_rfl⟩
  simpa only [Function.comp_apply,arc_here,Real.sqrt_zero,add_zero] using g.upper hx.1

theorem necessary [Nonempty C] (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hs : τ ∈ Ioc (0:ℝ) (1/4))
    (hr : Recovery p l h b U Q (τ^3) R) : τ^2/4 ≤ R := by
  have r : RowsOn (Ignition.trial p l h b U Q 0 (kick b U Q τ)) (Trigger.tube b U Q) (τ^3) := by
    intro c
    filter_upwards [kick_within d hp Q hs c] with z h using (fun _ => h)
  obtain ⟨q,h,e⟩ := hr _ (kick_c1 b U Q hs.1) (fun _ _ hx => kick_zero τ (.inl hx)) r
  have hc := ((kick_c1 b U Q hs.1).continuous.sub
    (Carrier.recover_c1 d h.solution).continuous).abs
  have k := (Trigger.tube_ae b U Q hc R).mp e _ (Trigger.terminal_mem b U Q)
  have g := fitted_upper d hp hz h (Trigger.terminal_mem b U Q)
  rw [Trigger.amp_center b U Q rfl rfl rfl rfl] at g
  linarith only [g,(abs_sub_le_iff.mp k).1,kick_terminal b U Q hs]

end Lower

section Exponent

open TransportBound TransportLimit MeasureTheory

variable {b U Q τ ε R : ℝ} {w : Scalar} {x : X}

open Filter Topology

theorem cube_root (he : ε ∈ Ioc (0:ℝ) (1/64)) :
    ∃ τ ∈ Ioc (0:ℝ) (1/4), τ^3 = ε ∧ τ^2 = ε ^ (2/3 : ℝ) := by
  let z := ε ^ (1/3:ℝ)
  have h : z^3 = ε := by
    unfold z
    rw [← Real.rpow_mul_natCast he.1.le]
    norm_num
  have u : z ≤ 1/4 :=
    le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by norm_num)
      (h.le.trans (he.2.trans (by norm_num)))
  refine ⟨z,⟨Real.rpow_pos_of_pos he.1 _,u⟩,h,?_⟩
  unfold z
  rw [← Real.rpow_mul_natCast he.1.le]
  norm_num

theorem small_scale {α a : ℝ} (K : ℝ) (ha : 0 < a) (hα : 2/3 < α) :
    ∃ ε ∈ Ioc (0:ℝ) a, K * ε ^ α < ε ^ (2/3 : ℝ) / 4 := by
  have h := sub_pos.mpr hα
  have c : Continuous (fun x : ℝ => K * x ^ (α-2/3)) :=
    continuous_const.mul (Real.continuous_rpow_const h.le)
  have e : ∀ᶠ ε in 𝓝 (0:ℝ), K*ε ^ (α-2/3) < 1/4 :=
    (c.continuousAt (x:=0)).eventually_lt continuousAt_const
      (by rw [Real.zero_rpow h.ne',mul_zero]; norm_num)
  have i : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioc (0:ℝ) a := Ioc_mem_nhdsGT ha
  obtain ⟨x,hx,hk⟩ := (i.and (e.filter_mono nhdsWithin_le_nhds)).exists
  rw [Real.rpow_sub hx.1,← mul_div_assoc] at hk
  have g := (div_lt_iff₀ (Real.rpow_pos_of_pos hx.1 _)).mp hk
  exact ⟨x,hx,g.trans_eq (by ring)⟩
variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I] [DecidableEq I]
  {p : Flow C E I} {l h : I}

/-- Hölder-type estimates to the family of exact, zero-initial
solutions. The chosen exact solution may depend on the trial field. -/
def HasRate (p : Flow C E I) (l h : I) (b U Q α : ℝ) :=
  ∃ K > 0, ∃ a > 0, ∀ ε ∈ Ioc (0:ℝ) a, Recovery p l h b U Q ε (K*ε^α)

theorem upper_bound (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (he : ε ∈ Ioc (0:ℝ) (1/64)) :
    Recovery p l h b U Q ε (3/4*ε^(2/3 : ℝ)) := by
  obtain ⟨τ,hs,e,q⟩ := cube_root he
  rw [← q,← e]
  exact sufficient d hp hz hs (by linarith)

theorem lower_bound [Nonempty C] (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (he : ε ∈ Ioc (0:ℝ) (1/64))
    (hr : Recovery p l h b U Q ε R) : ε^(2/3 : ℝ) /4 ≤ R := by
  obtain ⟨τ,hs,e,q⟩ := cube_root he
  rw [← e] at hr
  rw [← q]
  exact necessary d hp hz hs hr

theorem optimal_exponent [Nonempty C] (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (α : ℝ) :
    HasRate p l h b U Q α ↔ α ≤ 2/3 := by
  constructor
  · rintro ⟨K,_,a,ha,u⟩
    apply le_of_not_gt
    intro k
    obtain ⟨z,g,t⟩ := small_scale K (lt_min ha (by norm_num : (0:ℝ) < 1/64)) k
    have e := le_min_iff.mp g.2
    exact (not_lt.mpr (lower_bound d hp hz ⟨g.1,e.2⟩ (u z ⟨g.1,e.1⟩))) t
  intro k
  refine ⟨3/4,by norm_num,1/64,by norm_num,fun ε he => ?_⟩
  obtain ⟨τ,hs,e,q⟩ := cube_root he
  have b := Real.rpow_le_rpow_of_exponent_ge he.1 (he.2.trans (by norm_num)) k
  rw [← e]
  apply sufficient d hp hz hs
  rw [e,q]
  linarith only [b]

end Exponent

end Kasumi.TransportOnset

end

#print axioms Kasumi.TransportOnset.weight_rate
#print axioms Kasumi.TransportOnset.ceiling_rate
#print axioms Kasumi.TransportOnset.weight_pos
#print axioms Kasumi.TransportOnset.weight_ge
#print axioms Kasumi.TransportOnset.ceiling_pos
#print axioms Kasumi.TransportOnset.ceiling_le
#print axioms Kasumi.TransportOnset.shape_gap
#print axioms Kasumi.TransportOnset.segment_barrier
#print axioms Kasumi.TransportOnset.Trial.frame
#print axioms Kasumi.TransportOnset.Trial.amp_bound
#print axioms Kasumi.TransportOnset.Trial.scaled_amp
#print axioms Kasumi.TransportOnset.Trial.scaled_speed
#print axioms Kasumi.TransportOnset.Trial.first
#print axioms Kasumi.TransportOnset.Trial.early
#print axioms Kasumi.TransportOnset.Trial.initial_scale
#print axioms Kasumi.TransportOnset.dissipation
#print axioms Kasumi.TransportOnset.Trial.late
#print axioms Kasumi.TransportOnset.Trial.excess
#print axioms Kasumi.TransportOnset.small_cube
#print axioms Kasumi.TransportOnset.small_fourth
#print axioms Kasumi.TransportOnset.cube_scale
#print axioms Kasumi.TransportOnset.Trial.shadow
#print axioms Kasumi.TransportOnset.shear_trial
#print axioms Kasumi.TransportOnset.line_error
#print axioms Kasumi.TransportOnset.full_slab
#print axioms Kasumi.TransportOnset.in_tube
#print axioms Kasumi.TransportOnset.sufficient
#print axioms Kasumi.TransportOnset.ramp_rate
#print axioms Kasumi.TransportOnset.ramp_c1
#print axioms Kasumi.TransportOnset.ramp_bounds
#print axioms Kasumi.TransportOnset.ramp_ceiling
#print axioms Kasumi.TransportOnset.ramp_gain
#print axioms Kasumi.TransportOnset.seed_c1
#print axioms Kasumi.TransportOnset.kick_c1
#print axioms Kasumi.TransportOnset.kick_zero
#print axioms Kasumi.TransportOnset.seed_range
#print axioms Kasumi.TransportOnset.kick_range
#print axioms Kasumi.TransportOnset.seed_rate
#print axioms Kasumi.TransportOnset.kick_defect
#print axioms Kasumi.TransportOnset.kick_error
#print axioms Kasumi.TransportOnset.kick_terminal
#print axioms Kasumi.TransportOnset.kick_within
#print axioms Kasumi.TransportOnset.fitted_upper
#print axioms Kasumi.TransportOnset.necessary
#print axioms Kasumi.TransportOnset.cube_root
#print axioms Kasumi.TransportOnset.small_scale
#print axioms Kasumi.TransportOnset.upper_bound
#print axioms Kasumi.TransportOnset.lower_bound
#print axioms Kasumi.TransportOnset.optimal_exponent
