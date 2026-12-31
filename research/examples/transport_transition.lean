import transport_scale

/-! Sensitivity for all row tolerances and positive regularizations.
A positive, ordered and monotone trial class already forces the
small-residual amplification and the intermediate delay scale.
Uniform estimates for both this class and unrestricted candidates
give the same joint asymptotic constant. At large tolerances the
two classes have different growth. All bounds refer to the same
zero-initial transfer on a three-dimensional material tube. -/

noncomputable section
namespace Kasumi.TransportTransition
open Set Coupled General

section Elapsed

open TransportBound TransportScale

variable {δ α t ε γ s e : ℝ}

theorem root_small (hd : δ ∈ Ioc (0:ℝ) (1/4)) : Real.sqrt δ ∈ Ioc (0:ℝ) (1/2) :=
  ⟨Real.sqrt_pos.mpr hd.1,Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hd.2]⟩⟩

theorem amp_min (ht : t ∈ Icc (0:ℝ) 1) : t^2/8 ≤ amplitude t := by
  have h : t^2 ≤ 1 := (pow_le_pow_left₀ ht.1 ht.2 2).trans_eq (one_pow _)
  rw [amplitude,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg t)]

theorem amp_max (t : ℝ) : amplitude t ≤ t^2/4 := by
  rw [amplitude,div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg (t^2)]

theorem elapsed_lower (hd : δ ∈ Ioc (0:ℝ) (1/4)) :
    1/(2*Real.sqrt δ) ≤ elapsed δ 1 := by
  have h := hd.1
  obtain ⟨n,k⟩ := root_small hd
  have low (u) (hu : u ∈ Icc (0:ℝ) (Real.sqrt δ)) :
      1/(2*δ) ≤ mobility δ u := by
    apply one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg h (amplitude_nonneg u))
    have e := (pow_le_pow_left₀ hu.1 hu.2 2).trans_eq (Real.sq_sqrt h.le)
    linarith only [amp_max u,e,h]
  have m := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) n.le
    (continuous_const.intervalIntegrable 0 _) ((mobility_cont h).intervalIntegrable 0 _) low
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at m
  apply le_trans _ (elapsed_mono h (k.trans (by norm_num : (1:ℝ)/2 ≤ 1)))
  refine le_trans ?_ m
  apply le_of_eq
  field_simp
  linarith only [Real.sq_sqrt h.le]

theorem elapsed_upper (hd : δ ∈ Ioc (0:ℝ) (1/4)) :
    elapsed δ 1 ≤ 6/Real.sqrt δ := by
  have h := hd.1
  obtain ⟨n,k⟩ := root_small hd
  let d := δ+1/4
  have dl : 1/4 ≤ d := le_add_of_nonneg_left h.le
  have g : 0 < d := by unfold d; positivity
  have q : 1/2 ≤ Real.sqrt d := (Real.le_sqrt (by norm_num) g.le).mpr (by linarith only [dl])
  have r : 1/d ≤ 2/Real.sqrt δ :=
    (div_le_div_iff₀ g n).mpr (by unfold d;linarith only [k,h])
  have tr : Real.arctan (Real.sqrt d/Real.sqrt δ) ≤ 2 :=
    (Real.arctan_lt_pi_div_two _).le.trans (by linarith only [Real.pi_le_four])
  have u : Real.arctan (Real.sqrt d / Real.sqrt δ)/(Real.sqrt δ*Real.sqrt d) ≤ 4/Real.sqrt δ :=
    (div_le_div_iff₀ (by positivity) n).mpr
      (by linarith only [mul_le_mul_of_nonneg_left tr n.le,mul_le_mul_of_nonneg_left q n.le])
  have w : Real.arctan (Real.sqrt d / Real.sqrt δ)/(Real.sqrt δ*Real.sqrt d)/(4*d) ≤
      4/Real.sqrt δ :=
    (div_le_iff₀ (by positivity)).mpr (u.trans
      (le_mul_of_one_le_right (by positivity) (by unfold d;linarith only [h])))
  rw [closed_form h,primitive]
  rw [one_mul]
  exact (add_le_add r w).trans_eq (by ring)

theorem best_lower (hd : δ ∈ Ioc (0:ℝ) (1/4)) :
    1/(16*Real.sqrt δ) ≤ best δ := by
  have h := hd.1
  have u : 1/8 ≤ δ+1/8 := le_add_of_nonneg_left h.le
  exact (show 1/(16*Real.sqrt δ) = 1/8*(1/(2*Real.sqrt δ)) by ring).trans_le
    (mul_le_mul u (elapsed_lower hd) (by positivity) (by positivity))

end Elapsed

section Window

open TransportBound TransportScale

variable {δ α t ε γ s e : ℝ}

def margin (γ e : ℝ) := 4*(1-γ)*e^2/γ

def multiplier (γ α : ℝ) := 2*(1-γ)*α

theorem margin_nonneg (hg : γ ∈ Ioo (0:ℝ) 1) (e : ℝ) : 0 ≤ margin γ e :=
  div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hg.2.le))
    (sq_nonneg _)) hg.1.le

theorem multiplier_nonneg (hg : γ ∈ Ioo (0:ℝ) 1) (ha : 0 ≤ α) : 0 ≤ multiplier γ α :=
  mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hg.2.le)) ha

theorem threshold {D : ℝ} (ha : 0 ≤ α) (hg : γ ∈ Ioo (0:ℝ) 1)
    (he : 0 ≤ e) (ht : t ∈ Icc (0:ℝ) 1) (hr : |D| ≤ t*e/2)
    (hk : margin γ e < multiplier γ α * |D|) :
    |D| ≤ γ*(α*amplitude t) := by
  have g := hg.1
  have k := sub_pos.mpr hg.2
  have h := hk.trans_le (mul_le_mul_of_nonneg_left hr (multiplier_nonneg hg ha))
  unfold margin multiplier at h
  have z := (div_lt_iff₀ g).mp h
  have q : 4*e ≤ γ*α*t := by
    apply le_of_not_gt
    intro h0
    linarith only [z,mul_le_mul_of_nonneg_right h0.le
      (show 0 ≤ (1-γ)*e by positivity)]
  linarith only [hr,mul_le_mul_of_nonneg_left (amp_min ht) (mul_nonneg g.le ha),
    mul_le_mul_of_nonneg_right q ht.1]

theorem floor {a y : ℝ} (hd : 0 < δ) (ha : α ∈ Icc (0:ℝ) 1)
    (hg : γ ∈ Ioo (0:ℝ) 1) (hf : a = α*amplitude t)
    (hc : |phase δ y-a| ≤ γ*(α*amplitude t)) :
    multiplier γ α * (δ+amplitude t) ≤ TransportBound.slope δ (phase δ y) := by
  have h := mul_le_of_le_one_left hd.le
    ((mul_le_of_le_one_left ha.1 (sub_le_self 1 hg.1.le)).trans ha.2)
  unfold multiplier TransportBound.slope
  linarith only [h,(abs_le.mp hc).1,hf,le_max_left (phase δ y) 0]

theorem forcing {y r : ℝ} (hd : 0 < δ) (ha : 0 ≤ α)
    (hg : γ ∈ Ioo (0:ℝ) 1) (hr : |r| ≤ ε)
    (h : multiplier γ α * (δ+amplitude t) ≤ TransportBound.slope δ (phase δ y)) :
    |multiplier γ α * (r / TransportBound.slope δ (phase δ y))| ≤ ε*mobility δ t := by
  have m := multiplier_nonneg hg ha
  have n := amplitude_nonneg t
  have k := (abs_nonneg _).trans hr
  rw [abs_mul,abs_of_nonneg m,abs_div,abs_of_pos (slope_pos hd _),mobility,
    ← mul_div_assoc,mul_one_div,div_le_div_iff₀ (slope_pos hd _) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h k,mul_le_mul_of_nonneg_left
    hr (mul_nonneg m (add_nonneg hd.le n))]

end Window

section Buffer

open TransportBound TransportScale

variable {δ α t ε γ s e : ℝ}

variable {a v y r : ℝ → ℝ}

namespace TraceBounds

variable (p : TransportScale.Path δ α ε a v y r)
include p

theorem coarse (ht : t ∈ Icc (0:ℝ) 1) :
    |phase δ (y t) - a t| ≤ t*(ε/δ)/2 :=
  (p.rough ht).trans_eq (by ring)

theorem outside (hg : γ ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (h : margin γ (ε/δ) < multiplier γ α * |phase δ (y t) - a t|) :
    |multiplier γ α * (r t / TransportBound.slope δ (phase δ (y t)))| ≤ ε*mobility δ t :=
  forcing p.reg.1 p.level.1 hg (p.bound t ht)
    (floor p.reg.1 p.level hg (p.amp t)
      (threshold p.level.1 hg (div_nonneg p.error_nonneg p.reg.1.le) ht (coarse p ht) h))

theorem weighted (hg : γ ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    multiplier γ α * |phase δ (y t)-a t| ≤ margin γ (ε/δ) + ε*elapsed δ t := by
  let m := multiplier γ α
  let z := fun s => m*(phase δ (y s)-a s)
  let g := fun s => margin γ (ε/δ) + ε*elapsed δ s
  have hm : 0 ≤ m := multiplier_nonneg hg p.level.1
  have n := margin_nonneg hg (ε/δ)
  have h := p.reg.1
  have k (s) (hs : s ∈ Icc (0:ℝ) 1) := mul_nonneg p.error_nonneg (elapsed_nonneg h hs.1)
  have i : Icc 0 t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right ht.2
  have dz (s) (hs : s ∈ Icc 0 t) :=
    ((phase_trace h p.flow s (i hs)).sub (p.clock.da s (i hs))).const_mul m
  have dg (s) (_ : s ∈ Icc 0 t) :=
    ((elapsed_rate h s).const_mul ε).const_add (margin γ (ε/δ))
  have a0 : z 0 = 0 := by simp [z,p.zero,p.clock.zero,phase_zero]
  have g0 : 0 ≤ g 0 := by simpa only [g,elapsed_zero,mul_zero,add_zero] using n
  have test (s) (hs : s ∈ Icc 0 t) (hl : g s < |z s|) :
      |m * (r s / TransportBound.slope δ (phase δ (y s)))| ≤ ε*mobility δ s := by
    apply outside p hg (i hs)
    unfold z g at hl
    rw [abs_mul,abs_of_nonneg hm] at hl
    exact lt_of_le_of_lt (le_add_of_nonneg_right (k _ (i hs))) hl
  have pos : 0 ≤ g t-z t := by
    refine barrier (f := fun s => g s-z s) ht.1 (fun s hs => (dg s hs).sub (dz s hs))
      (by simpa only [a0,sub_zero] using g0) ?_
    intro s hs hx
    have q := (abs_le.mp (test s hs ((sub_neg.mp hx).trans_le (le_abs_self (z s))))).2
    have l := mul_le_of_le_one_right (p.clock.speed s (i hs)) (Trigger.cut_bin (y s)).2
    linarith only [q,mul_le_mul_of_nonneg_left l hm]
  have neg : 0 ≤ g t+z t := by
    refine barrier (f := fun s => g s+z s) ht.1 (fun s hs => (dg s hs).add (dz s hs))
      (by simpa only [a0,add_zero] using g0) ?_
    intro s hs hx
    change g s+z s < 0 at hx
    have q := (abs_le.mp (test s hs
      ((show g s < -z s by linarith only [hx]).trans_le (neg_le_abs _)))).1
    have w : phase δ (y s) ≤ a s := by
      apply le_of_not_gt
      intro e
      have g' : 0 ≤ g s := add_nonneg n (k _ (i hs))
      exact (not_lt.mpr (add_nonneg g' (mul_nonneg hm (sub_nonneg.mpr e.le)))) hx
    rw [shape_lag h p.reg.2 (p.clock.box s (i hs)) w,mul_one,add_sub_cancel_left]
    linarith only [q]
  have o : |z t| ≤ g t := abs_le.mpr ⟨by linarith only [neg],sub_nonneg.mp pos⟩
  rw [show z t = m*(phase δ (y t)-a t) from rfl,abs_mul,abs_of_nonneg hm] at o
  exact o

end TraceBounds

end Buffer

section Moduli

open TransportBound TransportScale

variable {δ α t ε γ s e : ℝ}

def budget (δ ε γ : ℝ) :=
  ε + (ε/δ)^2/2 + (ε/δ)^2/(2*γ) + ε*elapsed δ 1/(8*(1-γ))

theorem rearrange (hg : γ ∈ Ioo (0:ℝ) 1) {D : ℝ}
    (h : multiplier γ α * D ≤ margin γ e + ε*elapsed δ 1) :
    α/4 * D ≤ e^2/(2*γ) + ε*elapsed δ 1/(8*(1-γ)) := by
  have k := hg.1
  have j := sub_pos.mpr hg.2
  apply le_of_mul_le_mul_left _ (show 0 < 8*(1-γ) by positivity)
  rw [mul_add,mul_div_cancel₀ _ (by positivity : 8*(1-γ) ≠ 0)]
  have eq : 8*(1-γ)*(e^2/(2*γ)) = margin γ e := by
    unfold margin
    field_simp
    ring
  rw [eq]
  unfold multiplier at h
  linarith only [h]

variable {a v y r : ℝ → ℝ}

namespace TraceBounds

variable (p : TransportScale.Path δ α ε a v y r)
include p

theorem phase_cost (hg : γ ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    α/4 * |phase δ (y t)-a t| ≤
      (ε/δ)^2/(2*γ) + ε*elapsed δ 1/(8*(1-γ)) :=
  rearrange hg ((weighted p hg ht).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (elapsed_mono p.reg.1 ht.2) p.error_nonneg)))

theorem precise (hg : γ ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    |y t - lift δ (a t)| ≤ budget δ ε γ := by
  have d := p.reg.1
  have n := p.level.1
  have k := div_nonneg p.error_nonneg d.le
  have D := (coarse p ht).trans
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left k ht.2) zero_le_two)
  have u : a t ≤ α/8 := by
    rw [p.amp]
    linarith only [mul_le_mul_of_nonneg_left (amplitude_small ht) n]
  have hk : phase δ (y t) ≤ α/8 + ε/δ/2 := by linarith only [(abs_le.mp D).2,u]
  have w := lift_change p.reg.1 (show 0 ≤ α/8+ε/δ/2 by positivity) hk
    (u.trans (le_add_of_nonneg_right (by positivity)))
  rw [lift_phase d] at w
  unfold budget
  linarith only [w,phase_cost p hg ht,mul_le_mul_of_nonneg_left D d.le,
    mul_le_mul_of_nonneg_left D k,mul_div_cancel₀ ε d.ne']

theorem modest (ht : t ∈ Icc (0:ℝ) 1) :
    |y t - lift δ (a t)| ≤ 2*ε/Real.sqrt δ + 3*(ε/δ)^2/2 := by
  have d := p.reg.1
  have k := (root_small p.reg).2
  have h : ε ≤ ε/Real.sqrt δ/2 := by
    rw [le_div_iff₀ zero_lt_two,le_div_iff₀ (Real.sqrt_pos.mpr d)]
    linarith only [mul_le_mul_of_nonneg_left k p.error_nonneg]
  have e := precise p (show (1/2:ℝ) ∈ Ioo (0:ℝ) 1 by constructor <;> norm_num) ht
  have g := mul_le_mul_of_nonneg_left (elapsed_upper p.reg) p.error_nonneg
  unfold budget at e
  rw [← mul_div_assoc,mul_comm ε 6,mul_div_assoc] at g
  rw [mul_div_assoc 2 ε]
  linarith only [e,h,g]

end TraceBounds

end Moduli

section Raw

open TransportBound TransportScale

variable {δ α t ε γ s e : ℝ}

theorem shape_range (hd : δ ∈ Ioc (0:ℝ) (1/4)) (x : ℝ) :
    0 ≤ Trigger.shape δ x ∧ Trigger.shape δ x ≤ 2 := by
  have e : Trigger.active x ≤ 1 := min_le_left _ _
  have h : Trigger.root δ x ≤ 2 := Real.sqrt_le_iff.mpr
    ⟨by norm_num,by linarith only [e,pow_le_pow_left₀ hd.1.le hd.2 2]⟩
  exact ⟨mul_nonneg (Real.sqrt_nonneg _) (Trigger.cut_bin x).1,
    (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Trigger.cut_bin x).2).trans h⟩

variable {a v y r : ℝ → ℝ}

namespace TraceBounds

variable (p : TransportScale.Path δ α ε a v y r)
include p

theorem raw (hv : ∀ s ∈ Icc (0:ℝ) 1, v s ≤ 1/4) (ht : t ∈ Icc (0:ℝ) 1) :
    |y t - lift δ (a t)| ≤ 1+ε := by
  have i : Icc 0 t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right ht.2
  have g (s) (hs : s ∈ Icc (0:ℝ) 1) :
      2*v s*Trigger.shape δ (y s) + r s ≤ 1+ε := by
    obtain ⟨hn,hk⟩ := shape_range p.reg (y s)
    have k := mul_le_mul (hv s hs) hk hn (by norm_num)
    linarith only [k,(abs_le.mp (p.bound s hs)).2]
  have h1 : 0 ≤ t*(1+ε)-y t := by
    refine barrier (f := fun s => s*(1+ε)-y s) ht.1
      (fun s hs => ((hasDerivAt_id' s).mul_const (1+ε)).sub (p.flow s (i hs)))
      (by simp [p.zero]) (fun s hs _ => ?_)
    rw [one_mul]
    exact sub_nonneg.mpr (g s (i hs))
  have h2 : 0 ≤ t*ε+y t := by
    refine barrier (f := fun s => s*ε+y s) ht.1
      (fun s hs => ((hasDerivAt_id' s).mul_const ε).add (p.flow s (i hs)))
      (by simp [p.zero]) (fun s hs _ => ?_)
    rw [one_mul]
    have w := mul_nonneg (mul_nonneg zero_le_two (p.clock.speed s (i hs)))
      (shape_range p.reg (y s)).1
    linarith only [w,(abs_le.mp (p.bound s (i hs))).1]
  have u := p.clock.box t ht
  have hn : 0 ≤ lift δ (a t) :=
    (lift_zero δ).symm.trans_le ((lift_strict p.reg.1).monotone u.1)
  have l := mul_le_of_le_one_left p.error_nonneg ht.2
  rw [abs_sub_le_iff]
  constructor
  · linarith only [h1,ht.2,l,hn]
  linarith only [h2,l,lift_small p.reg.2 u]

end TraceBounds

/-- A comparison function for the least radius. The two summands in
the first branch balance at ε = δ sqrt(δ). The comparison function
has a jump at ε = δ. No jump is asserted for the least radius. -/
def size (δ ε : ℝ) :=
  if ε ≤ δ then ε/Real.sqrt δ + (ε/δ)^2 else 1+ε

variable {a v y r : ℝ → ℝ}

namespace TraceBounds

variable (p : TransportScale.Path δ α ε a v y r)
include p

theorem broad (hv : ∀ s ∈ Icc (0:ℝ) 1, v s ≤ 1/4) (ht : t ∈ Icc (0:ℝ) 1) :
    |y t - lift δ (a t)| ≤ 2 * size δ ε := by
  have h := p.error_nonneg
  unfold size
  split_ifs
  · have e := modest p ht
    rw [mul_div_assoc] at e
    linarith only [e,sq_nonneg (ε/δ)]
  linarith only [raw p hv ht,h]

end TraceBounds

end Raw

section ProofRows

open TransportBound TransportScale MeasureTheory

variable {b U Q δ ε γ θ e R : ℝ} {w : Scalar} {x : X}
variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I] [DecidableEq I]
  {p : Flow C E I} {l h : I}

/-- The same inequalities are available for the raw fields used to
evaluate the bulk equations. They have no sign or range restriction. -/
theorem all_rows (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : p.geo.zone = univ) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (hw : ContDiff ℝ 1 w) (hi : ∀ z : X, z 0 = 0 → w z = 0)
    (he : Carrier.Within (Carrier.shift p l h w (input b U Q δ w)) ε)
    (hx : x 0 ∈ Icc (0:ℝ) 1) :
    |w x - Trigger.path b U Q δ x| ≤
      min (1+ε) (2*ε/Real.sqrt δ + 3*(ε/δ)^2/2) := by
  have r := (Carrier.within_univ_iff d hp hw (input_cont _ _ _ _ hw.continuous) hz).mp he
  have g := line_path (x:=x) b U Q hd hw (hi _ (arc_time _ _ _ _)) (fun _ _ => r _)
  have e := TraceBounds.raw g (fun _ _ => (le_abs_self _).trans (Trigger.speed_bound _ _ _ _)) hx
  have l := TraceBounds.modest g hx
  simpa only [Function.comp_apply,arc_here,lift_amp] using le_min e l

theorem controls (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (proof : ∀ {α : ℝ} {a v y r : ℝ → ℝ}, TransportScale.Path δ α ε a v y r →
      (∀ s ∈ Icc (0:ℝ) 1, v s ≤ 1/4) →
      ∀ t ∈ Icc (0:ℝ) 1, |y t - lift δ (a t)| ≤ R) :
    Control p l h b U Q δ ε R := by
  intro w hw hi he
  have r := (tube_rows d hp hw (input b U Q δ w) (input_cont _ _ _ _ hw.continuous) hz).mp he
  filter_upwards [ae_restrict_mem (Trigger.tube_closed b U Q).measurableSet] with x hx
  have g := line_path b U Q hd hw
    (hi _ (TransportLimit.inside hx (left_mem_Icc.mpr zero_le_one)) (arc_time _ _ _ _))
    (fun _ hs => r _ (TransportLimit.inside hx hs))
  have e := proof g (fun _ _ => (le_abs_self _).trans (Trigger.speed_bound _ _ _ _)) _ hx.1
  simpa only [Function.comp_apply,arc_here,lift_amp] using e

theorem upper (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ε : ℝ) :
    Control p l h b U Q δ ε (2*size δ ε) :=
  controls d hp hz hd (fun a s _ => TraceBounds.broad a s)

theorem upper_precise (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (ε : ℝ) (hg : γ ∈ Ioo (0:ℝ) 1) :
    Control p l h b U Q δ ε (budget δ ε γ) :=
  controls d hp hz hd (fun a _ _ => TraceBounds.precise a hg)

theorem witness (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hr : Control p l h b U Q δ ε R)
    (hw : ContDiff ℝ 1 w) (hi : ∀ z : X, z 0 = 0 → w z = 0)
    (he : ∀ z ∈ Trigger.tube b U Q, |defect b U Q δ w z| ≤ ε) :
    |w (Trigger.terminal U Q) - Trigger.path b U Q δ (Trigger.terminal U Q)| ≤ R := by
  have rows := (tube_rows d hp hw _ (input_cont b U Q δ hw.continuous) hz).mpr he
  have e := hr w hw (fun z _ => hi z) rows
  have c := (hw.continuous.sub (Trigger.path_c1 b U Q δ).continuous).abs
  exact (Trigger.tube_ae b U Q c R).mp e _ (Trigger.terminal_mem b U Q)

end ProofRows

section Positive

open TransportBound TransportScale MeasureTheory

variable {b U Q δ ε γ θ e R : ℝ} {w : Scalar} {x : X}

theorem probe_bound (b U Q : ℝ) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (hg : θ ∈ Icc (0:ℝ) (δ/8)) (hn : 0 ≤ γ) (hc : θ*elapsed δ 1 ≤ γ*δ)
    (hx : x 0 ∈ Icc (0:ℝ) 1) :
    |defect b U Q δ (probe b U Q δ θ) x| ≤ 2*(1+γ)*θ := by
  have hd' := hd.1
  have ht := hg.1
  have ha := amplitude_nonneg (x 0)
  obtain ⟨k,l⟩ := level_range b U Q x
  have u := (displaced_range b U Q hd.1 hg.1 hx).1
  have e := (mul_le_mul (mul_le_of_le_one_left ht l)
    (elapsed_mono hd.1 hx.2) (elapsed_nonneg hd.1 hx.1) ht).trans hc
  have hs : δ + displaced b U Q δ θ x ≤ (1+γ)*(δ+amplitude (x 0)) := by
    rw [displaced,amp_level]
    linarith only [e,mul_le_of_le_one_left ha l,mul_nonneg hn ha]
  have hm := mobility_pos hd.1 (x 0)
  rw [probe_defect b U Q hd hg hx,abs_of_nonneg (by positivity)]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hs zero_le_two)
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ht l) hm.le)
    (by positivity) (by positivity))
  rw [mobility]
  have d : 0 < δ+amplitude (x 0) := by positivity
  apply le_of_eq
  field_simp
  ring

end Positive

section LagRoot

open TransportBound TransportScale

variable {δ α t ε γ s e : ℝ}

/-- Difference between the positive-regularization root and the
unregularized one, expressed in the phase coordinate. -/
def loss (δ u : ℝ) := Real.sqrt (δ^2+u^2)-u

theorem loss_range (hd : 0 < δ) {u : ℝ} (hu : 0 ≤ u) :
    loss δ u ∈ Icc (0:ℝ) δ := by
  unfold loss
  refine ⟨sub_nonneg.mpr ((Real.le_sqrt hu (by positivity)).mpr
    (le_add_of_nonneg_left (sq_nonneg _))),?_⟩
  rw [sub_le_iff_le_add,Real.sqrt_le_iff]
  exact ⟨by positivity,by linarith only [mul_nonneg hd.le hu]⟩

theorem loss_scale (hd : 0 < δ) {u : ℝ} (hu : 0 ≤ u) :
    4*u*(loss δ u)^2 ≤ δ^3 := by
  have e : δ ≤ Real.sqrt (δ^2+u^2) :=
    (Real.le_sqrt hd.le (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))
  have g : (δ+u)*loss δ u ≤ δ^2 := by
    apply le_trans (mul_le_mul_of_nonneg_right (add_le_add e (le_refl u)) (loss_range hd hu).1)
    rw [loss,← sq_sub_sq,Real.sq_sqrt (by positivity)]
    linarith
  have k := pow_le_pow_left₀ (mul_nonneg (add_nonneg hd.le hu) (loss_range hd hu).1) g 2
  apply le_of_mul_le_mul_left _ hd
  linarith only [k,mul_nonneg (sq_nonneg (δ-u)) (sq_nonneg (loss δ u))]

theorem root_residual (hd : 0 < δ) (he : 0 ≤ e)
    (hm : δ ≤ e^2) {a v u : ℝ}
    (hs : v^2 ≤ a) (hu : 0 ≤ u) (hi : a ≤ u + (e^2-δ)/8) :
    |2*v*loss δ u| ≤ δ*e := by
  have h := sub_nonneg.mpr hm
  have k := pow_le_pow_left₀ (loss_range hd hu).1 (loss_range hd hu).2 2
  apply le_of_sq_le_sq _ (mul_nonneg hd.le he)
  rw [sq_abs]
  linarith only [loss_scale hd hu,mul_le_mul_of_nonneg_right (hs.trans hi)
    (sq_nonneg (loss δ u)),mul_le_mul_of_nonneg_left k h,mul_nonneg h (sq_nonneg δ)]

theorem speed_square (b U Q : ℝ) (x : X) :
    (Trigger.speed b U Q x)^2 ≤ Trigger.amp b U Q x := by
  have k := (Trigger.beta_bounds b U Q x).2
  have h : 1 ≤ 1+(x 0)^2 := le_add_of_nonneg_right (sq_nonneg _)
  have e : 4*Trigger.beta b U Q x ≤ (1+(x 0)^2)^3 :=
    (show 4*Trigger.beta b U Q x ≤ 1 by linarith only [k]).trans (one_le_pow₀ h)
  apply le_trans _ (mul_le_of_le_one_right (Trigger.amp_bounds b U Q x).1
    ((div_le_one (by positivity)).mpr e))
  apply le_of_eq
  rw [Trigger.speed,Trigger.amp]
  field_simp
  ring

end LagRoot

section Orderly

open TransportBound TransportScale MeasureTheory

variable {b U Q δ ε γ θ e R : ℝ} {w : Scalar} {x : X}

/-- Restricted numerical class. The wall and initial state are exact.
At most a quarter of the unit excess has been transferred, and the
transfer is nondecreasing along the forward material lines in the tube. -/
structure Forward (b U Q : ℝ) (w : Scalar) : Prop where
  smooth : ContDiff ℝ 1 w
  zero : ∀ x : X, x 0 = 0 → w x = 0
  wall : ∀ x, Trigger.wall b U Q x → w x = 0
  range : ∀ x ∈ Trigger.tube b U Q, w x ∈ Icc (0:ℝ) (1/4)
  inc : ∀ x ∈ Trigger.tube b U Q, 0 ≤ Carrier.rate b U w x

theorem forward_rest (b U Q : ℝ) : Forward b U Q 0 :=
  ⟨contDiff_const,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => ⟨le_rfl,by norm_num⟩,
    fun _ _ => by simp [Carrier.rate,dx,Pi.zero_def]⟩

theorem forward_probe (b U Q : ℝ) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (hg : θ ∈ Icc (0:ℝ) (δ/8)) : Forward b U Q (probe b U Q δ θ) := by
  refine ⟨probe_c1 b U Q θ hd.1,fun _ h => probe_zero δ θ (.inl h),
    fun _ h => probe_zero δ θ (.inr h),?_,?_⟩
  · intro x hx
    have k := displaced_small b U Q hd.1 hg hx.1
    exact ⟨(lift_zero _).symm.trans_le ((lift_strict hd.1).monotone k.1),
      (lift_small hd.2 k).trans (by norm_num)⟩
  intro x hx
  have e := probe_defect b U Q hd hg hx.1
  rw [TransportBound.defect,Pi.sub_apply] at e
  have k : 0 ≤ input b U Q δ (probe b U Q δ θ) x :=
    Trigger.law_nonneg b U Q δ hx.1.1 _ _
  have h₁ := hd.1
  have h₂ := hg.1
  have h₃ := (level_range b U Q x).1
  have h₄ := mobility_pos hd.1 (x 0)
  have h₅ := (displaced_small b U Q hd.1 hg hx.1).1
  exact k.trans (sub_nonneg.mp (e.symm ▸ (by positivity :
    0 ≤ 2*(δ+displaced b U Q δ θ x)*(level b U Q x*θ*mobility δ (x 0)))))

/-- The unregularized delay branch re-used as an approximate transfer
for a positive regularization. -/
def delayed (b U Q θ : ℝ) := Ignition.wait b U Q (fun _ => θ)

theorem delayed_history (b U Q : ℝ) (h : 0 ≤ θ) :
    Ignition.History b U Q 0 (delayed b U Q θ) :=
  Ignition.waiting b U Q (θ:=fun _ => θ) contDiff_const (fun _ => h)

theorem delayed_forward (b U Q : ℝ) (h : 0 ≤ θ) : Forward b U Q (delayed b U Q θ) := by
  have p := delayed_history b U Q h
  refine ⟨p.smooth,p.initial,p.wall,?_,?_⟩
  · intro z hz
    have g := Ignition.dominant p le_rfl hz.1.1
    exact ⟨g.1,(g.2.trans (Trigger.path_le _ _ _ (by norm_num) _)).trans (by norm_num)⟩
  intro z hz
  rw [p.balance]
  exact Trigger.law_nonneg b U Q 0 hz.1.1 _ _

theorem delayed_error (b U Q : ℝ) (hd : 0 < δ) (he : 0 ≤ e)
    (hm : δ ≤ e^2) (x : X) :
    |defect b U Q δ (delayed b U Q ((e^2-δ)/8)) x| ≤ δ*e := by
  let θ := (e^2-δ)/8
  let a := Trigger.amp b U Q x
  let u := max (a-θ) 0
  have hθ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hm) (by norm_num)
  have hu : 0 ≤ u := le_max_right _ _
  have ha : a ≤ u + θ := sub_le_iff_le_add.mp (le_max_left _ _)
  have k : u ≤ 1/4 := max_le ((sub_le_self _ hθ).trans
    (Trigger.amp_bounds b U Q x).2) (by norm_num)
  have g : u^2 ≤ 1/4 := (pow_le_pow_left₀ hu k 2).trans (by norm_num)
  have q (d : ℝ) : input b U Q d (delayed b U Q θ) x =
      2 * Trigger.speed b U Q x * Real.sqrt (d^2+u^2) := by
    rw [input_eq,show delayed b U Q θ x = u^2 by rfl,Trigger.shape,
      Trigger.cut_active g,mul_one,Trigger.root,Trigger.active,max_eq_left (sq_nonneg _),
      min_eq_right (g.trans (by norm_num))]
  have eq : Carrier.rate b U (delayed b U Q θ) x = input b U Q 0 (delayed b U Q θ) x :=
    (delayed_history b U Q hθ).balance x
  rw [TransportBound.defect,Pi.sub_apply,eq,q,q,
    zero_pow (by decide : 2 ≠ 0),zero_add,Real.sqrt_sq hu,abs_sub_comm,← mul_sub]
  exact root_residual hd he hm (speed_square b U Q x) hu ha

theorem delayed_gap (b U Q : ℝ) (hd : 0 < δ) (he : e ∈ Icc (0:ℝ) 1) (hm : δ ≤ e^2) :
    e^2/64 ≤ Trigger.path b U Q δ (Trigger.terminal U Q) -
      delayed b U Q ((e^2-δ)/8) (Trigger.terminal U Q) := by
  have h : e^2 ≤ 1 := (pow_le_pow_left₀ he.1 he.2 2).trans_eq (one_pow _)
  have a : 0 ≤ (1:ℝ)/8-(e^2-δ)/8 := by linarith only [h,hd]
  rw [Trigger.path_center b U Q δ rfl rfl rfl rfl,delayed,Ignition.wait,Evolve.start,
    Trigger.amp_center b U Q rfl rfl rfl rfl,max_eq_left a]
  linarith only [mul_nonneg a (sub_nonneg.mpr hm),hd]

end Orderly

section Physical

open TransportBound TransportScale MeasureTheory

variable {b U Q δ ε γ θ e R : ℝ} {w : Scalar} {x : X}
variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I] [DecidableEq I]
  {p : Flow C E I} {l h : I}

omit [Fintype C] [Fintype I] in
theorem ordered_energies (d : Carrier.Pair p l h b U) (a : Forward b U Q w)
    (δ : ℝ) (c : C) (hx : x ∈ Trigger.tube b U Q) :
    let z := Carrier.shift p l h w (input b U Q δ w)
    0 < (z.field c l).e x ∧ (z.field c l).e x < (z.field c h).e x ∧
    0 ≤ z.input c x l - p.input c x l := by
  dsimp only
  rw [(Carrier.cold d _ _ c x).1,(Carrier.hot d _ _ c x).1,
    (Carrier.cold d _ _ c x).2.1,add_sub_cancel_left]
  have k := a.range x hx
  exact ⟨add_pos_of_pos_of_nonneg (Ignition.base_pos hx.1.1) k.1,
    by linarith only [k.2],Trigger.law_nonneg b U Q δ hx.1.1 _ _⟩

def Constrained (p : Flow C E I) (l h : I) (b U Q δ ε R : ℝ) :=
  ∀ w : Scalar, Forward b U Q w →
    RowsOn (Carrier.shift p l h w (input b U Q δ w)) (Trigger.tube b U Q) ε →
    ∀ᵐ z ∂volume.restrict (Trigger.tube b U Q), |w z - Trigger.path b U Q δ z| ≤ R

def forwardPrice (p : Flow C E I) (l h : I) (b U Q δ ε : ℝ) :=
  sInf {R | Constrained p l h b U Q δ ε R}

omit [Fintype C] in
theorem restrict (hr : Control p l h b U Q δ ε R) :
    Constrained p l h b U Q δ ε R :=
  fun w hw => hr w hw.smooth (fun _ _ => hw.zero _)

theorem forward_witness (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hr : Constrained p l h b U Q δ ε R)
    (hw : Forward b U Q w)
    (he : ∀ z ∈ Trigger.tube b U Q, |defect b U Q δ w z| ≤ ε) :
    |w (Trigger.terminal U Q) - Trigger.path b U Q δ (Trigger.terminal U Q)| ≤ R := by
  have rows := (tube_rows d hp hw.smooth _ (input_cont b U Q δ hw.smooth.continuous) hz).mpr he
  have e := hr w hw rows
  have c := (hw.smooth.continuous.sub (Trigger.path_c1 b U Q δ).continuous).abs
  exact (Trigger.tube_ae b U Q c R).mp e _ (Trigger.terminal_mem b U Q)

theorem positive_gap (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (hg : θ ∈ Icc (0:ℝ) (δ/8)) (hn : 0 ≤ γ) (hc : θ*elapsed δ 1 ≤ γ*δ)
    (he : 2*(1+γ)*θ ≤ ε) (hr : Constrained p l h b U Q δ ε R) :
    2*θ*best δ ≤ R := by
  have k := forward_witness d hp hz hr (forward_probe b U Q hd hg)
    (fun _ hx => (probe_bound b U Q hd hg hn hc hx.1).trans he)
  exact (probe_peak b U Q hd.1 hg.1).trans (abs_sub_le_iff.mp k).1

theorem linear_gap (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (he : ε ∈ Icc (0:ℝ) (δ*Real.sqrt δ)) (hr : Constrained p l h b U Q δ ε R) :
    ε/Real.sqrt δ/64 ≤ R := by
  have k := hd.1
  have n := he.1
  have u : ε/8 ∈ Icc (0:ℝ) (δ/8) := by
    have q := (mul_le_of_le_one_right k.le
      ((root_small hd).2.trans (by norm_num))).trans (le_refl δ)
    exact ⟨by positivity,div_le_div_of_nonneg_right (he.2.trans q) (by norm_num)⟩
  have h : ε/8*elapsed δ 1 ≤ 1*δ := by
    have e := mul_le_mul_of_nonneg_left (elapsed_upper hd) u.1
    apply e.trans
    rw [← mul_div_assoc,div_le_iff₀ (Real.sqrt_pos.mpr k)]
    linarith only [he.2,mul_nonneg k.le (Real.sqrt_nonneg δ)]
  have g := positive_gap d hp hz hd u zero_le_one h (by linarith only [n]) hr
  have l := mul_le_mul_of_nonneg_left (best_lower hd) (mul_nonneg zero_le_two u.1)
  exact (show ε/Real.sqrt δ/64 = 2*(ε/8)*(1/(16*Real.sqrt δ)) by ring).trans_le (l.trans g)

theorem quadratic_gap (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (he : ε ∈ Icc (δ*Real.sqrt δ) δ) (hr : Constrained p l h b U Q δ ε R) :
    (ε/δ)^2/64 ≤ R := by
  have g : Real.sqrt δ ≤ ε/δ := (le_div_iff₀' hd.1).mpr he.1
  have k : ε/δ ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.sqrt_nonneg _).trans g,(div_le_one hd.1).mpr he.2⟩
  have z : δ ≤ (ε/δ)^2 :=
    (Real.sq_sqrt hd.1.le).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) g 2)
  have a := forward_witness d hp hz hr (delayed_forward b U Q
    (div_nonneg (sub_nonneg.mpr z) (by norm_num : (0:ℝ) ≤ 8)))
    (fun _ _ => (delayed_error b U Q hd.1 k.1 z _).trans_eq (mul_div_cancel₀ ε hd.1.ne'))
  exact (delayed_gap b U Q hd.1 k z).trans (abs_sub_le_iff.mp a).2

end Physical

section Saturated

open TransportBound TransportScale MeasureTheory

variable {b U Q δ ε γ θ e R : ℝ} {w : Scalar} {x : X}

theorem stopped (b U Q : ℝ) (hd : 0 < δ) (x : X) :
    |defect b U Q δ 0 x| = |2 * Trigger.speed b U Q x * δ| := by
  have a : Carrier.rate b U 0 x = 0 := by simp [Carrier.rate,dx,Pi.zero_def]
  rw [TransportBound.defect,Pi.sub_apply,a,zero_sub,abs_neg,input,Pi.zero_apply,
    add_zero,sub_zero,Trigger.law_stopped b U Q hd.le]

theorem stopped_gap (b U Q : ℝ) (hd : 0 < δ) (R : ℝ) :
    (∀ᵐ z ∂volume.restrict (Trigger.tube b U Q), |(0:ℝ)-Trigger.path b U Q δ z| ≤ R) ↔
    1/64 + δ/4 ≤ R := by
  simp only [zero_sub,abs_neg,abs_of_nonneg (Trigger.path_nonneg b U Q hd.le _)]
  exact Trigger.path_max_ae b U Q hd.le R
variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I] [DecidableEq I]
  {p : Flow C E I} {l h : I}

theorem stopped_rows (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hd : 0 < δ) (ε : ℝ) :
    RowsOn (Carrier.shift p l h 0 (input b U Q δ 0)) (Trigger.tube b U Q) ε ↔
    3 * Real.sqrt 3 / 16 * δ ≤ ε := by
  have k := tube_rows (w:=0) d hp contDiff_const (input b U Q δ 0)
    (input_cont b U Q δ continuous_const) hz (ε:=ε)
  change (RowsOn _ _ _ ↔ ∀ x ∈ Trigger.tube b U Q, |defect b U Q δ 0 x| ≤ ε) at k
  rw [k]
  constructor
  · intro h
    have e := h _ (Trigger.peak_mem b U Q)
    rw [stopped _ _ _ hd,Trigger.peak_speed] at e
    linarith only [(le_abs_self _).trans e]
  intro h x _
  have e := (Trigger.stopped_max b U Q hd.le).mpr h x 1
  rwa [stopped _ _ _ hd,← Trigger.law_stopped _ _ _ hd.le x 1]


theorem saturation_floor (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hd : 0 < δ)
    (he : 3*Real.sqrt 3/16*δ ≤ ε) (hr : Constrained p l h b U Q δ ε R) :
    1/64 + δ/4 ≤ R :=
  (stopped_gap b U Q hd R).mp
    (hr _ (forward_rest b U Q) ((stopped_rows d hp hz hd ε).mpr he))

omit [Fintype C] in
theorem saturation_cap (p : Flow C E I) (l h : I) (b U Q ε : ℝ)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) :
    Constrained p l h b U Q δ ε (1/4) := by
  intro w hw _
  filter_upwards [ae_restrict_mem (Trigger.tube_closed b U Q).measurableSet] with x hx
  have a := hw.range x hx
  have q := Trigger.path_bounds b U Q hd.1.le hd.2 x
  rw [abs_sub_le_iff]
  constructor <;> linarith only [a.1,a.2,q.1,q.2]

theorem comparable (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (he : ε ∈ Icc (0:ℝ) δ) (hr : Constrained p l h b U Q δ ε R) :
    (ε/Real.sqrt δ + (ε/δ)^2)/128 ≤ R := by
  have n := hd.1
  have u := (root_small hd).1
  have a := div_nonneg he.1 n.le
  have f : Real.sqrt δ*(ε/δ*Real.sqrt δ) = ε := by
    rw [show Real.sqrt δ*(ε/δ*Real.sqrt δ) = (ε/δ)*(Real.sqrt δ)^2 by ring,
      Real.sq_sqrt n.le,div_mul_cancel₀ _ n.ne']
  rcases le_total ε (δ*Real.sqrt δ) with q|q
  · have l : ε/δ ≤ Real.sqrt δ := (div_le_iff₀' n).mpr q
    have g := linear_gap d hp hz hd ⟨he.1,q⟩ hr
    have k : (ε/δ)^2 ≤ ε/Real.sqrt δ := by
      apply (le_div_iff₀ u).mpr
      linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l a) u.le,f]
    linarith only [k,g]
  have l : Real.sqrt δ ≤ ε/δ := (le_div_iff₀' n).mpr q
  have g := quadratic_gap d hp hz hd ⟨q,he.2⟩ hr
  have k : ε/Real.sqrt δ ≤ (ε/δ)^2 := by
    apply (div_le_iff₀ u).mpr
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l a) u.le,f]
  linarith only [k,g]

def capped (δ ε : ℝ) := min (size δ ε) 1

theorem physical_lower (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (he : 0 ≤ ε) (hr : Constrained p l h b U Q δ ε R) : capped δ ε /128 ≤ R := by
  unfold capped size
  split_ifs with e
  · exact (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans
      (comparable d hp hz hd ⟨he,e⟩ hr)
  have a : Real.sqrt 3 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have u := le_of_not_ge e
  have k : 3*Real.sqrt 3/16*δ ≤ ε :=
    (mul_le_of_le_one_left hd.1.le (by linarith only [a])).trans u
  linarith only [saturation_floor d hp hz hd.1 k hr,hd.1,min_le_right (1+ε) 1]

theorem physical_upper (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ε : ℝ) :
    Constrained p l h b U Q δ ε (2*capped δ ε) := by
  unfold capped
  rcases le_total (size δ ε) 1 with u|u
  · rw [min_eq_left u]
    exact restrict (upper d hp hz hd ε)
  rw [min_eq_right u]
  intro w hw he
  filter_upwards [saturation_cap p l h b U Q ε hd w hw he] with x hx
  exact hx.trans (by norm_num)

theorem physical_price (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) :
    forwardPrice p l h b U Q δ ε ∈ Icc (capped δ ε/128) (2*capped δ ε) := by
  let s := {R | Constrained p l h b U Q δ ε R}
  have k : 2*capped δ ε ∈ s := physical_upper d hp hz hd ε
  have e : ∀ R ∈ s, capped δ ε/128 ≤ R := fun _ h => physical_lower d hp hz hd he h
  exact ⟨le_csInf ⟨_,k⟩ e,csInf_le ⟨_,e⟩ k⟩

end Saturated

section Unrestricted

open TransportBound TransportScale MeasureTheory

variable {b U Q δ ε γ θ e R : ℝ} {w : Scalar} {x : X}

def carried (b U Q : ℝ) (f : ℝ → ℝ) (x : X) := level b U Q x * f (x 0)

theorem carried_c1 (b U Q : ℝ) {f : ℝ → ℝ} (h : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (carried b U Q f) :=
  (contDiff_const.mul (Trigger.beta_c1 b U Q)).mul (h.comp (contDiff_apply ℝ ℝ (0:Slot)))

theorem carried_rate (b U Q : ℝ) {f : ℝ → ℝ} (h : ContDiff ℝ 1 f)
    {D : ℝ} (hd : HasDerivAt f D (x 0)) :
    Carrier.rate b U (carried b U Q f) x = level b U Q x * D := by
  have k := arc_value b U (carried_c1 b U Q h) x (x 0)
  have e : carried b U Q f ∘ arc b U x = fun t => level b U Q x * f t := by
    funext t
    rw [Function.comp_apply,carried,arc_time,level,arc,Trigger.beta_along]
    rfl
  rw [e,arc_here] at k
  exact k.unique (hd.const_mul _)

/-- The next witness is solely for the unrestricted class of raw
numerical candidates. Its thermal energy can be negative. -/
def drop (b U Q ε : ℝ) := carried b U Q (fun t => t*(-ε/2))

theorem drop_c1 (b U Q ε : ℝ) : ContDiff ℝ 1 (drop b U Q ε) :=
  carried_c1 b U Q (contDiff_id.mul contDiff_const)

theorem drop_zero (b U Q ε : ℝ) (hx : x 0 = 0) : drop b U Q ε x = 0 := by
  simp [drop,carried,hx]

theorem drop_error (b U Q : ℝ) (hd : 0 < δ) (he : δ ≤ ε)
    (hx : 0 ≤ x 0) : |defect b U Q δ (drop b U Q ε) x| ≤ ε := by
  have d : HasDerivAt (fun t => t*(-ε/2)) (-ε/2) (x 0) := by
    simpa only [one_mul] using (hasDerivAt_id' (x 0)).mul_const (-ε/2)
  have k : Carrier.rate b U (drop b U Q ε) x = level b U Q x * (-ε/2) :=
    carried_rate b U Q (contDiff_id.mul contDiff_const) d
  have h := hd.le.trans he
  obtain ⟨n,r⟩ := level_range b U Q x
  have s := Trigger.speed_nonneg b U Q hx
  have l : drop b U Q ε x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos n (mul_nonpos_of_nonneg_of_nonpos hx
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) zero_le_two))
  have f : Trigger.shape δ (drop b U Q ε x) = δ := by
    rw [Trigger.shape,Trigger.cut_active (l.trans (by norm_num)),mul_one,Trigger.root,
      Trigger.active,max_eq_right l,min_eq_right zero_le_one,add_zero,Real.sqrt_sq hd.le]
  rw [TransportBound.defect,Pi.sub_apply,k,input_eq,f,abs_le]
  have m := mul_le_of_le_one_left h r
  have a := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Trigger.speed_bound b U Q x)) hd.le
  constructor
  · linarith only [m,a,he]
  linarith only [h,mul_nonneg n h,mul_nonneg s hd.le]

theorem drop_terminal (b U Q ε : ℝ) :
    drop b U Q ε (Trigger.terminal U Q) = -ε/2 := by
  rw [drop,carried,level,Trigger.beta_center b U Q rfl rfl rfl rfl,
    show Trigger.terminal U Q 0 = 1 by rfl]
  ring
variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I] [DecidableEq I]
  {p : Flow C E I} {l h : I}

theorem large_gap (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hd : 0 < δ) (he : δ ≤ ε)
    (hr : Control p l h b U Q δ ε R) : 1/64 + ε/2 ≤ R := by
  have e := witness d hp hz hr (drop_c1 b U Q ε) (fun _ h => drop_zero b U Q ε h)
    (fun _ h => drop_error b U Q hd he h.1.1)
  rw [drop_terminal,Trigger.path_center b U Q δ rfl rfl rfl rfl] at e
  linarith only [(abs_sub_le_iff.mp e).2,hd]


omit [Fintype C] [Fintype I] in
theorem cold_not_positive (d : Carrier.Pair p l h b U) (Q δ : ℝ) (c : C)
    (he : 2*(1+b^2) ≤ ε) :
    let w := drop b U Q ε
    let z := Carrier.shift p l h w (input b U Q δ w)
    (z.field c l).e (Trigger.terminal U Q) ≤ 0 := by
  dsimp only
  rw [(Carrier.cold d _ _ c _).1,drop_terminal,show Trigger.terminal U Q 0 = 1 by rfl]
  linarith only [he]

theorem raw_lower (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (he : 0 ≤ ε) (hr : Control p l h b U Q δ ε R) : size δ ε /128 ≤ R := by
  unfold size
  split_ifs with e
  · exact comparable d hp hz hd ⟨he,e⟩ (restrict hr)
  linarith only [large_gap d hp hz hd.1 (le_of_not_ge e) hr,he]

theorem all_tolerances (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) :
    price p l h b U Q δ ε ∈ Icc (size δ ε/128) (2*size δ ε) := by
  let s := {R | Control p l h b U Q δ ε R}
  have k : 2*size δ ε ∈ s := upper d hp hz hd ε
  have e : ∀ R ∈ s, size δ ε/128 ≤ R := fun _ h => raw_lower d hp hz hd he h
  exact ⟨le_csInf ⟨_,k⟩ e,csInf_le ⟨_,e⟩ k⟩

theorem monotone_price (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) :
    forwardPrice p l h b U Q δ ε ≤ price p l h b U Q δ ε := by
  have b : BddBelow {R | Constrained p l h b U Q δ ε R} :=
    ⟨_,fun _ h => physical_lower d hp hz hd he h⟩
  exact le_csInf ⟨_,upper d hp hz hd ε⟩ (fun _ h => csInf_le b (restrict h))

end Unrestricted

section Normalized

open TransportBound TransportScale

variable {δ α t ε γ s e : ℝ}

def ratioRoot (δ ε : ℝ) := Real.sqrt (ε/(δ*Real.sqrt δ))

def low (q : ℝ × ℝ) := scaled q.1 / (1+q.2)

def high (q : ℝ × ℝ) :=
  Real.sqrt q.1 + q.2^2/2 + q.2/2 +
    (scaled q.1/(q.1+1/8))/(8*(1-q.2))

theorem low_zero : low (0,0) = Real.pi/8 := by simp [low,scaled_zero]

theorem high_zero : high (0,0) = Real.pi/8 := by
  rw [high]
  simp only [scaled_zero,Real.sqrt_zero]
  ring

theorem low_cont : ContinuousAt low (0,0) :=
  ((ContinuousAt.comp (f:=Prod.fst) (x:=((0,0):ℝ×ℝ)) scaled_regular (continuousAt_fst (p:=((0,0):ℝ×ℝ)))).div
    (continuousAt_const.add continuousAt_snd) (by norm_num))

theorem high_cont : ContinuousAt high (0,0) := by
  have a := continuousAt_fst (p:=((0,0):ℝ×ℝ))
  have b := continuousAt_snd (p:=((0,0):ℝ×ℝ))
  have g : ContinuousAt (fun q : ℝ×ℝ => scaled q.1/(q.1+1/8)) (0,0) :=
    (ContinuousAt.comp (f:=Prod.fst) (x:=((0,0):ℝ×ℝ)) scaled_regular a).div (a.add continuousAt_const) (by norm_num)
  exact ((a.sqrt.add ((b.pow 2).div_const 2)).add (b.div_const 2)).add
    (g.div (continuousAt_const.mul (continuousAt_const.sub b)) (by norm_num))

theorem root_sq (hd : 0 < δ) (he : 0 < ε) :
    (ratioRoot δ ε)^2 = ε/(δ*Real.sqrt δ) := Real.sq_sqrt (by positivity)

theorem normalize (hd : 0 < δ) (he : 0 < ε) (hg : γ = ratioRoot δ ε) :
    Real.sqrt δ * (ε/δ)^2/ε = γ^2 := by
  rw [hg,root_sq hd he]
  have k := Real.sqrt_pos.mpr hd
  field_simp
  linarith only [congrArg (fun r : ℝ => r * δ * ε^2) (Real.sq_sqrt hd.le)]

theorem upper_reduction (hd : 0 < δ) (he : 0 < ε)
    (hg : γ = ratioRoot δ ε) :
    Real.sqrt δ * budget δ ε γ / ε = high (δ,γ) := by
  have u := Real.sqrt_pos.mpr hd
  have g : 0 < γ := hg.symm ▸ Real.sqrt_pos.mpr (by positivity : 0 < ε/(δ*Real.sqrt δ))
  have eq : Real.sqrt δ * elapsed δ 1 = scaled δ / (δ+1/8) :=
    (eq_div_iff (by positivity)).mpr (by rw [← rescale hd,best]; ring)
  have a : Real.sqrt δ*ε/ε = Real.sqrt δ := mul_div_cancel_right₀ _ he.ne'
  have b : Real.sqrt δ*((ε/δ)^2/2)/ε = γ^2/2 :=
    (show _ = Real.sqrt δ*(ε/δ)^2/ε/2 by ring).trans (by rw [normalize hd he hg])
  have c : Real.sqrt δ*((ε/δ)^2/(2*γ))/ε = γ/2 :=
    (show _ = Real.sqrt δ*(ε/δ)^2/ε/(2*γ) by ring).trans
      (by rw [normalize hd he hg]; field_simp; ring)
  have d : Real.sqrt δ*(ε*elapsed δ 1/(8*(1-γ)))/ε =
      (scaled δ/(δ+1/8))/(8*(1-γ)) := by
    rw [← eq]
    calc
      _ = (Real.sqrt δ*ε/ε)*elapsed δ 1/(8*(1-γ)) := by ring
      _ = _ := by rw [a]
  rw [budget,mul_add,mul_add,mul_add,add_div,add_div,add_div,a,b,c,d]
  rfl

end Normalized

section Brackets

open TransportBound TransportScale MeasureTheory

variable {b U Q δ ε γ θ e R : ℝ} {w : Scalar} {x : X}

theorem allocation (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 < ε)
    (hg : γ = ratioRoot δ ε) (ha : γ ∈ Ioc (0:ℝ) (1/3)) :
    ∃ θ ∈ Icc (0:ℝ) (δ/8), θ * elapsed δ 1 ≤ γ*δ ∧ 2*(1+γ)*θ = ε := by
  have u := (root_small hd).1
  have d := hd.1
  have g := ha.1
  have e : γ^2*(δ*Real.sqrt δ) = ε := by
    rw [hg,root_sq hd.1 he,div_mul_cancel₀ _ (by positivity)]
  have b := pow_le_pow_left₀ g.le ha.2 2
  have n : ε ≤ δ/4 := by
    have k := mul_le_mul b (root_small hd).2 u.le (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left k d.le,e,d]
  let θ := ε/(2*(1+γ))
  have k : 0 ≤ θ := by unfold θ; positivity
  have f : θ ≤ ε/2 :=
    div_le_div_of_nonneg_left he.le zero_lt_two (by linarith only [g])
  refine ⟨θ,⟨k,by linarith only [f,n]⟩,?_,mul_div_cancel₀ _ (by positivity)⟩
  have m := mul_le_mul f (elapsed_upper hd) (elapsed_nonneg d zero_le_one)
    (by positivity)
  apply m.trans
  rw [← mul_div_assoc,div_le_iff₀ u]
  linarith only [mul_le_mul_of_nonneg_right ha.2
    (show 0 ≤ γ*δ*Real.sqrt δ by positivity),e]
variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I] [DecidableEq I]
  {p : Flow C E I} {l h : I}

theorem forward_linear (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 < ε)
    (hg : γ = ratioRoot δ ε) (ha : γ ∈ Ioc (0:ℝ) (1/3)) :
    best δ*ε/(1+γ) ≤ forwardPrice p l h b U Q δ ε := by
  obtain ⟨z,k,c,j⟩ := allocation hd he hg ha
  have g := ha.1
  refine le_csInf ⟨_,saturation_cap p l h b U Q ε hd⟩ (fun R hr => ?_)
  have x := positive_gap d hp hz hd k g.le c j.le hr
  rw [div_le_iff₀' (by positivity),← j]
  linarith only [mul_le_mul_of_nonneg_left x (add_nonneg zero_le_one g.le)]

theorem joint_bounds (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 < ε)
    (ha : ratioRoot δ ε ∈ Ioc (0:ℝ) (1/3)) :
    low (δ,ratioRoot δ ε) ≤ Real.sqrt δ * forwardPrice p l h b U Q δ ε / ε ∧
    Real.sqrt δ * forwardPrice p l h b U Q δ ε / ε ≤ Real.sqrt δ * price p l h b U Q δ ε / ε ∧
    Real.sqrt δ * price p l h b U Q δ ε / ε ≤ high (δ,ratioRoot δ ε) := by
  have u := (root_small hd).1
  have g := ha.1
  have e := forward_linear d hp hz hd he rfl ha
  have f := monotone_price d hp hz hd he.le
  have bb : BddBelow {R | Control p l h b U Q δ ε R} :=
    ⟨_,fun _ h => raw_lower d hp hz hd he.le h⟩
  have k : price p l h b U Q δ ε ≤ budget δ ε (ratioRoot δ ε) :=
    csInf_le bb (upper_precise d hp hz hd ε ⟨ha.1,ha.2.trans_lt (by norm_num)⟩)
  refine ⟨?_,div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left f u.le) he.le,?_⟩
  · change scaled δ / (1+ratioRoot δ ε) ≤ _
    rw [← rescale hd.1]
    apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e u.le) he.le)
    apply le_of_eq
    field_simp
    ring
  rw [← upper_reduction hd.1 he rfl]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left k u.le) he.le

end Brackets

section Joint

open TransportBound TransportScale MeasureTheory

variable {b U Q δ ε γ θ e R : ℝ} {w : Scalar} {x : X}
variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I] [DecidableEq I]
  {p : Flow C E I} {l h : I}

open Filter Topology

/-- A joint limit with no prescribed relation between the parameters
beyond positive δ, ε and ε = o(δ sqrt(δ)). The restricted trial class
and unrestricted numerical fields have the same leading constant. -/
theorem joint_limit (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    {J : Type*} {F : Filter J} {D r : J → ℝ}
    (hpos : ∀ᶠ i in F, 0 < D i ∧ 0 < r i)
    (hd : Tendsto D F (𝓝 0))
    (hr : Tendsto (fun i => r i / (D i*Real.sqrt (D i))) F (𝓝 0)) :
    Tendsto (fun i => Real.sqrt (D i) * forwardPrice p l h b U Q (D i) (r i) / r i)
      F (𝓝 (Real.pi/8)) ∧
    Tendsto (fun i => Real.sqrt (D i) * price p l h b U Q (D i) (r i) / r i)
      F (𝓝 (Real.pi/8)) := by
  let g := fun i => ratioRoot (D i) (r i)
  have hg : Tendsto g F (𝓝 0) := by
    simpa only [g,ratioRoot,Real.sqrt_zero] using hr.sqrt
  have h0 := hd.prodMk_nhds hg
  have bot := low_cont.tendsto.comp h0
  have top := high_cont.tendsto.comp h0
  rw [low_zero] at bot
  rw [high_zero] at top
  have e : ∀ᶠ i in F,
      low (D i,g i) ≤ Real.sqrt (D i)*forwardPrice p l h b U Q (D i) (r i)/r i ∧
      Real.sqrt (D i)*forwardPrice p l h b U Q (D i) (r i)/r i ≤
        Real.sqrt (D i)*price p l h b U Q (D i) (r i)/r i ∧
      Real.sqrt (D i)*price p l h b U Q (D i) (r i)/r i ≤ high (D i,g i) := by
    filter_upwards [hpos,hd.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
      hg.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/3))] with i hn hu hm
    have k := hn.1
    have j := hn.2
    exact joint_bounds d hp hz ⟨k,hu.le⟩ j ⟨Real.sqrt_pos.mpr (by positivity),hm.le⟩
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' bot top
      (e.mono fun _ h => h.1) (e.mono fun _ h => h.2.1.trans h.2.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' bot top
      (e.mono fun _ h => h.1.trans h.2.1) (e.mono fun _ h => h.2.2)⟩

end Joint

end Kasumi.TransportTransition

end

#print axioms Kasumi.TransportTransition.root_small
#print axioms Kasumi.TransportTransition.amp_min
#print axioms Kasumi.TransportTransition.amp_max
#print axioms Kasumi.TransportTransition.elapsed_lower
#print axioms Kasumi.TransportTransition.elapsed_upper
#print axioms Kasumi.TransportTransition.best_lower
#print axioms Kasumi.TransportTransition.margin_nonneg
#print axioms Kasumi.TransportTransition.multiplier_nonneg
#print axioms Kasumi.TransportTransition.threshold
#print axioms Kasumi.TransportTransition.floor
#print axioms Kasumi.TransportTransition.forcing
#print axioms Kasumi.TransportTransition.TraceBounds.coarse
#print axioms Kasumi.TransportTransition.TraceBounds.outside
#print axioms Kasumi.TransportTransition.TraceBounds.weighted
#print axioms Kasumi.TransportTransition.rearrange
#print axioms Kasumi.TransportTransition.TraceBounds.phase_cost
#print axioms Kasumi.TransportTransition.TraceBounds.precise
#print axioms Kasumi.TransportTransition.TraceBounds.modest
#print axioms Kasumi.TransportTransition.shape_range
#print axioms Kasumi.TransportTransition.TraceBounds.raw
#print axioms Kasumi.TransportTransition.TraceBounds.broad
#print axioms Kasumi.TransportTransition.all_rows
#print axioms Kasumi.TransportTransition.controls
#print axioms Kasumi.TransportTransition.upper
#print axioms Kasumi.TransportTransition.upper_precise
#print axioms Kasumi.TransportTransition.witness
#print axioms Kasumi.TransportTransition.probe_bound
#print axioms Kasumi.TransportTransition.loss_range
#print axioms Kasumi.TransportTransition.loss_scale
#print axioms Kasumi.TransportTransition.root_residual
#print axioms Kasumi.TransportTransition.speed_square
#print axioms Kasumi.TransportTransition.forward_rest
#print axioms Kasumi.TransportTransition.forward_probe
#print axioms Kasumi.TransportTransition.delayed_history
#print axioms Kasumi.TransportTransition.delayed_forward
#print axioms Kasumi.TransportTransition.delayed_error
#print axioms Kasumi.TransportTransition.delayed_gap
#print axioms Kasumi.TransportTransition.ordered_energies
#print axioms Kasumi.TransportTransition.restrict
#print axioms Kasumi.TransportTransition.forward_witness
#print axioms Kasumi.TransportTransition.positive_gap
#print axioms Kasumi.TransportTransition.linear_gap
#print axioms Kasumi.TransportTransition.quadratic_gap
#print axioms Kasumi.TransportTransition.stopped
#print axioms Kasumi.TransportTransition.stopped_gap
#print axioms Kasumi.TransportTransition.stopped_rows
#print axioms Kasumi.TransportTransition.saturation_floor
#print axioms Kasumi.TransportTransition.saturation_cap
#print axioms Kasumi.TransportTransition.comparable
#print axioms Kasumi.TransportTransition.physical_lower
#print axioms Kasumi.TransportTransition.physical_upper
#print axioms Kasumi.TransportTransition.physical_price
#print axioms Kasumi.TransportTransition.carried_c1
#print axioms Kasumi.TransportTransition.carried_rate
#print axioms Kasumi.TransportTransition.drop_c1
#print axioms Kasumi.TransportTransition.drop_zero
#print axioms Kasumi.TransportTransition.drop_error
#print axioms Kasumi.TransportTransition.drop_terminal
#print axioms Kasumi.TransportTransition.large_gap
#print axioms Kasumi.TransportTransition.cold_not_positive
#print axioms Kasumi.TransportTransition.raw_lower
#print axioms Kasumi.TransportTransition.all_tolerances
#print axioms Kasumi.TransportTransition.monotone_price
#print axioms Kasumi.TransportTransition.low_zero
#print axioms Kasumi.TransportTransition.high_zero
#print axioms Kasumi.TransportTransition.low_cont
#print axioms Kasumi.TransportTransition.high_cont
#print axioms Kasumi.TransportTransition.root_sq
#print axioms Kasumi.TransportTransition.normalize
#print axioms Kasumi.TransportTransition.upper_reduction
#print axioms Kasumi.TransportTransition.allocation
#print axioms Kasumi.TransportTransition.forward_linear
#print axioms Kasumi.TransportTransition.joint_bounds
#print axioms Kasumi.TransportTransition.joint_limit
