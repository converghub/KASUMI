import power_threshold

/-! Uniform two-sided estimates and the sharp large-time law for the endpoint noise limit.

We normalize the admissible amplitude by rate T and compare it with the
largest constant c satisfying c * stake B t ≤ budget t for every t ≥ crest.
The near region t ≤ 4 and the tail t ≥ 4 require different estimates to
preserve the vanishing lag at the endpoint. For T ≥ 32 the resulting
errors in T³ * cutoff and B*(B+1)*T⁶ * noiseLimit are at most 26/T²
and 27/T², respectively. The bounds hold uniformly for B ≥ 1.
The local upper bound has a different power of T. Theorem separation
compares the two noise levels directly, with a uniform error bound. -/

noncomputable section
namespace Kasumi.Onset.Power
open Entropy Set Filter
open scoped Topology

variable {B R η d a m n t T : ℝ}

variable {c D r u w e : ℝ}


section Tail

def tailClock (t : ℝ) := 1/4-clock t

def scaledRate (t : ℝ) := 2*t/(1+t^2)

def loss (B x : ℝ) := increment x / (B*(B+1))

def stake (B t : ℝ) := scaledRate t * (1 + loss B (tailClock t))

def budget (t : ℝ) := 2*(1-2*(tailClock t)^2)

def constants (B : ℝ) :=
  Ici 0 ∩ {c : ℝ | ∀ t ∈ Ici crest, c * stake B t ≤ budget t}

def longConstant (B : ℝ) := sSup (constants B)

theorem tail_formula (t : ℝ) : tailClock t = 1/(4*(1+t^2)) := by
  unfold tailClock clock
  have p : 0 < 1+t^2 := by positivity
  field_simp

theorem tail_mem (t : ℝ) : tailClock t ∈ Ioc (0:ℝ) (1/4) :=
  ⟨sub_pos.mpr (clock_range t).2,sub_le_self _ (clock_range t).1⟩

theorem tail_decay (ht : 0 < t) : tailClock t ≤ 1/t := by
  rw [tail_formula,div_le_div_iff₀ (by positivity) ht]
  nlinarith only [sq_nonneg (t-1)]

theorem scaled_exact (t : ℝ) : tailClock t * scaledRate t = rate t := by
  rw [tail_formula,scaledRate,rate]
  have p : 0 < 1+t^2 := by positivity
  field_simp
  ring

theorem scaled_range (ht : 0 ≤ t) : scaledRate t ∈ Icc (0:ℝ) 1 := by
  unfold scaledRate
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith only [sq_nonneg (1-t)])⟩

theorem scaled_decay (ht : 0 < t) : scaledRate t ≤ 2/t := by
  rw [scaledRate,div_le_div_iff₀ (by positivity) ht]
  linarith

theorem product_base (h : 1 ≤ B) : 2 ≤ B*(B+1) := by nlinarith only [h]

theorem loss_range (h : 1 ≤ B) (hd : d ∈ Icc (0:ℝ) (1/4)) :
    loss B d ∈ Icc (0:ℝ) (1/32) := by
  have p := one_pos.trans_le h
  refine ⟨div_nonneg (increment_bound_pos hd) (by positivity),?_⟩
  rw [loss,div_le_iff₀ (by positivity),increment]
  linarith only [pow_le_pow_left₀ hd.1 hd.2 2,product_base h,sq_nonneg (d^2)]

theorem loss_step (h : 1 ≤ B) (hd : d ∈ Icc (0:ℝ) D) (hu : D ≤ 1/4) :
    loss B D - loss B d ≤ D-d := by
  have p := one_pos.trans_le h
  have a : 0 ≤ D := hd.1.trans hd.2
  rw [loss,loss,← sub_div,div_le_iff₀ (by positivity),increment,increment]
  have k := mul_le_mul_of_nonneg_left (product_base h) (sub_nonneg.mpr hd.2)
  have m := mul_le_mul_of_nonneg_left (show d+D ≤ 2 by linarith only [hd.2,hu])
    (sub_nonneg.mpr hd.2)
  have s := pow_le_pow_left₀ hd.1 hd.2 4
  linarith only [m,k,s]

theorem loss_weight (h : 1 ≤ B) (hd : d ∈ Icc (0:ℝ) D) (hu : D ≤ 1/4) :
    D * loss B d ≤ d * loss B D := by
  have p := one_pos.trans_le h
  have hs := Icc_subset_Icc_right hu hd
  have k := (chord_up (by norm_num : (1:ℝ) ≤ 2)).monotoneOn hs ⟨hd.1.trans hd.2,hu⟩ hd.2
  have m := mul_le_mul_of_nonneg_left k (mul_nonneg hd.1 (hd.1.trans hd.2))
  rw [loss,loss,← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity)]
  unfold chord at m
  unfold increment
  linarith only [m]

theorem budget_mem (t : ℝ) : budget t ∈ Icc (7/4:ℝ) 2 := by
  unfold budget
  constructor <;> linarith only [pow_le_pow_left₀ (tail_mem t).1.le (tail_mem t).2 2,sq_nonneg (tailClock t)]

theorem stake_mem (h : 1 ≤ B) (ht : 0 ≤ t) : stake B t ∈ Icc (0:ℝ) (33/32) := by
  have p := scaled_range ht
  have q := loss_range h (Ioc_subset_Icc_self (tail_mem t))
  have z := add_nonneg zero_le_one q.1
  exact ⟨mul_nonneg p.1 z,(mul_le_of_le_one_left z p.2).trans (by linarith only [q.2])⟩

theorem stake_late (h : 1 ≤ B) (ht : 0 < t) : stake B t ≤ 3/t := by
  have q := loss_range h (Ioc_subset_Icc_self (tail_mem t))
  refine (mul_le_mul (scaled_decay ht)
    (by linarith only [q.2] : 1+loss B (tailClock t) ≤ 3/2)
    (add_nonneg zero_le_one q.1) (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem long_start (h : 1 ≤ B) : (3/2:ℝ) ∈ constants B := by
  refine ⟨by norm_num,fun t ht => ?_⟩
  linarith only [(stake_mem h (crest_pos.le.trans ht)).2,(budget_mem t).1]

theorem long_unit (h : 1 ≤ B) (v : c ∈ constants B) : c < 31/16 := by
  have k := v.2 1 crest_small.le
  have q : tailClock 1 = 1/8 := by rw [tail_formula];norm_num
  have p := one_pos.trans_le h
  have n : 0 < loss B (1/8) := div_pos (by norm_num [increment]) (by positivity)
  rw [stake,budget,q,show scaledRate 1 = 1 by norm_num [scaledRate]] at k
  by_contra! e
  linarith only [k,e,mul_pos (show 0 < c by linarith only [e]) n]

theorem long_greatest (h : 1 ≤ B) : IsGreatest (constants B) (longConstant B) := by
  have b : IsClosed (constants B) := by
    unfold constants
    apply isClosed_Ici.inter
    simp_rw [setOf_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (continuous_id.mul continuous_const) continuous_const
  have g : IsCompact (constants B) :=
    isCompact_Icc.of_isClosed_subset b fun _ hc => ⟨hc.1,(long_unit h hc).le⟩
  exact g.isGreatest_sSup ⟨_,long_start h⟩

theorem long_range (h : 1 ≤ B) : longConstant B ∈ Ico (3/2:ℝ) (31/16) :=
  ⟨(long_greatest h).2 (long_start h),long_unit h (long_greatest h).1⟩

end Tail

section Normalized

def leading (d : ℝ) := 2*d*(1-2*d^2)

def remainder (d a m : ℝ) := 6*d^2*a*m + 4*d*a^2*m^2

def strain (B d a m r : ℝ) :=
  r*(1-a^2)*(1-(1+a^2)*m^2) + r*loss B d*(1-m^2)

theorem scale_identity (T : ℝ) (ht : 0 < t) : rate t * scale T t = rate T :=
  mul_div_cancel₀ _ (rate_pos ht).ne'

theorem normalized_identity (h : 1 ≤ B) (ht : t ∈ Icc crest T) (d c : ℝ)
    (em : m = c * rate T) :
    margin B d (scale T t) m = B * (B+1) * scale T t *
      (leading d - (remainder d (scale T t) m + c * strain B d (scale T t) m (rate t))) := by
  have p := one_pos.trans_le h
  have k := em.trans (congrArg (c * ·) (scale_identity T (crest_pos.trans_le ht.1)).symm)
  rw [k]
  unfold margin chord leading remainder strain loss
  have hp : 0 < B+1 := by positivity
  field_simp
  ring

theorem normalized (h : 1 ≤ B) (ht : t ∈ Icc crest T) (d c : ℝ)
    (em : m = c * rate T) :
    0 ≤ margin B d (scale T t) m ↔
      remainder d (scale T t) m + c * strain B d (scale T t) m (rate t) ≤ leading d := by
  have p := one_pos.trans_le h
  have j := (scale_range ht).1
  rw [normalized_identity h ht d c em,mul_nonneg_iff_of_pos_left (by positivity),sub_nonneg]

theorem leading_upper (hd : d ∈ Icc (0:ℝ) (tailClock t)) :
    leading d ≤ tailClock t * budget t := by
  have a := chord_up (by norm_num : (2:ℝ) ≤ 2)
  have x := Ioc_subset_Icc_self (tail_mem t)
  have j := a.monotoneOn (Icc_subset_Icc_right x.2 hd) x hd.2
  unfold chord at j
  unfold leading budget
  linarith only [j]

theorem leading_lower (hd : d ∈ Icc (0:ℝ) (tailClock t)) :
    d * budget t ≤ leading d := by
  have j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.1 hd.2 2) hd.1
  unfold leading budget
  linarith only [j]

theorem lag_range (ht : t ∈ Icc crest T) :
    clock T-clock t ∈ Icc (0:ℝ) (tailClock t) :=
  ⟨(clock_lag ⟨crest_pos.le.trans ht.1,ht.2⟩).1,sub_le_sub_right (clock_box T).2 _⟩

theorem lag_identity (t T : ℝ) : tailClock t = clock T-clock t + tailClock T := by
  unfold tailClock
  ring

theorem sharp_secant (ht : 0 < t) (hT : 0 < T) :
    rate t-rate T =
      (clock T-clock t)*(scaledRate t + 2*(t*T-1)/((1+T^2)*(T+t))) := by
  unfold rate clock scaledRate
  have a : 0 < 1+t^2 := by positivity
  have b : 0 < 1+T^2 := by positivity
  have c : 0 < T+t := by positivity
  field_simp
  ring

theorem correction (ht : 0 < t) (hT : 0 < T) :
    2*(t*T-1)/((1+T^2)*(T+t)) ≤ 2/T := by
  rw [div_le_div_iff₀ (by positivity) hT]
  linarith only [hT,ht,pow_pos hT 3]

theorem scale_decay (ht : t ∈ Icc crest T) : scale T t * scaledRate t ≤ 2/T := by
  have p := crest_pos.trans_le ht.1
  have q := p.trans_le ht.2
  have i := lag_range ht
  apply le_of_mul_le_mul_left _ (tail_mem t).1
  rw [mul_left_comm,scaled_exact,mul_comm (scale T t),scale_identity T p]
  have u : tailClock T ≤ tailClock t := by rw [lag_identity t T];linarith only [i.1]
  rw [← scaled_exact T]
  exact mul_le_mul u (scaled_decay q) (scaled_range q.le).1 (tail_mem t).1.le

theorem secular (ht : t ∈ Icc crest T) :
    rate t*(1-(scale T t)^2) ≤ (clock T-clock t)*(scaledRate t+6/T) := by
  have p := crest_pos.trans_le ht.1
  have q := p.trans_le ht.2
  have a := scale_range ht
  have i := lag_range ht
  have g := scale_decay ht
  have k : (scaledRate t+2/T)*(1+scale T t) ≤ scaledRate t + 6/T := by
    rw [show (6:ℝ)/T = 3*(2/T) by ring]
    linarith only [g,mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 2/T) a.2]
  have e : rate t*(1-(scale T t)^2) = (rate t-rate T)*(1+scale T t) := by
    rw [← scale_identity T p]
    ring
  rw [e,sharp_secant p q,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ i.1
  exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl (correction p q))
    (add_nonneg zero_le_one a.1.le)).trans k

theorem remainder_upper (hd : d ∈ Icc (0:ℝ) (1/4)) (ha : a ∈ Icc (0:ℝ) 1)
    (hm : m ∈ Icc (0:ℝ) e) (he : e ≤ 1/8) : remainder d a m ≤ 2*d*e := by
  have k := mul_nonneg hd.1 hm.1
  have f := mul_le_of_le_one_right hd.1 ha.2
  have j := mul_le_of_le_one_left hm.1 ((pow_le_pow_left₀ ha.1 ha.2 2).trans (by norm_num))
  have q := mul_le_mul_of_nonneg_left (f.trans hd.2) k
  have r := mul_le_mul_of_nonneg_left (j.trans (hm.2.trans he)) k
  unfold remainder
  linarith only [q,r,mul_le_mul_of_nonneg_left hm.2 hd.1]

end Normalized

section Bounds

theorem strain_upper (h : 1 ≤ B) (ht : t ∈ Icc crest T) (m : ℝ)
    (hs : rate t*(1-(scale T t)^2) ≤ (clock T-clock t)*(scaledRate t+e)) :
    strain B (clock T-clock t) (scale T t) m (rate t) ≤
      (clock T-clock t)*(stake B t+e) := by
  have p := crest_pos.trans_le ht.1
  have q := rate_pos p
  have x := scale_range ht
  have k := lag_range ht
  have b := (tail_mem t).2
  have j := loss_range h (Icc_subset_Icc_right b k)
  have r := mul_nonneg q.le (sub_nonneg.mpr (show (scale T t)^2 ≤ 1 by
    simpa using pow_le_pow_left₀ x.1.le x.2 2))
  have v := mul_le_of_le_one_right r (sub_le_self 1 (show
    0 ≤ (1+(scale T t)^2)*m^2 by positivity))
  have z := mul_le_of_le_one_right (mul_nonneg q.le j.1) (sub_le_self 1 (sq_nonneg m))
  have l := mul_le_mul_of_nonneg_left (loss_weight h k b) (scaled_range p.le).1
  rw [← mul_assoc,mul_comm (scaledRate t),scaled_exact] at l
  unfold strain stake
  linarith only [z,v,l,hs]

theorem strain_floor (hs : u ∈ Icc (0:ℝ) 1) (ha : a ∈ Ioc (0:ℝ) 1)
    (hz : a*u ≤ 2*e) (hj : w ∈ Icc (0:ℝ) (1/32))
    (hk : r-w ≤ e) (hm : m ∈ Icc (0:ℝ) e) (he : e ≤ 1/2) :
    u*(1+r)-4*e ≤
      u*(1-a^2)*(1-(1+a^2)*m^2) + u*w*(1-m^2) := by
  have v := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha.1.le ha.2) hs.1
  have l := mul_le_mul_of_nonneg_left hk hs.1
  have x := mul_le_of_le_one_left (hm.1.trans hm.2) hs.2
  have b := mul_le_of_le_one_left (sq_nonneg m) hs.2
  have i := mul_nonneg (mul_nonneg hs.1 (sq_nonneg (a^2))) (sq_nonneg m)
  have k := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hj.1 hs.2).trans
    (hj.2.trans (by norm_num : (1:ℝ)/32 ≤ 1))) (sq_nonneg m)
  have z := mul_le_mul_of_nonneg_left (hm.2.trans he) hm.1
  linarith only [v,l,x,b,i,k,z,hz,hm.2]

end Bounds

section Core

theorem turn_small : turn < 32 := by
  have q : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  nlinarith only [q,turn_square]

theorem time_small (hT : 32 ≤ T) : 1/T^2 ≤ 1/1024 := by
  have p : 0 < T := by linarith only [hT]
  exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hT])

theorem time_error (hT : 32 ≤ T) : 1/T^2 ∈ Ioc (0:ℝ) (1/8) := by
  have p : 0 < T := by linarith only [hT]
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by nlinarith only [hT])⟩

theorem critical_decay (hl : 1 < T) : critical T ≤ 1/T^2 := by
  have p : 0 < T := one_pos.trans hl
  rw [critical_formula hl,div_le_div_iff₀ (by nlinarith only [hl]) (by positivity)]
  nlinarith only [hl,mul_le_mul_of_nonneg_right (clock_box T).2 (sq_nonneg T)]

theorem small_rate (hT : 0 < T) : rate T ≤ 1/(2*T^3) := by
  rw [rate,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [sq_nonneg T]

theorem candidate_cap (hT : 32 ≤ T) (hc : c ≤ 2) : c * rate T ≤ critical T := by
  have hl : 1 < T := by linarith only [hT]
  have p := one_pos.trans hl
  have g : decline T ≤ 1/2 := by
    rw [decline,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hT (sq_nonneg T),sq_nonneg T,p]
  rw [critical,le_div_iff₀ (decline_pos hl),mul_right_comm]
  exact mul_le_of_le_one_left (rate_pos p).le (((mul_le_mul_of_nonneg_right hc (decline_pos hl).le)).trans
    (by linarith only [g]))

theorem core_cover (hT : 32 ≤ T) (ht : t ∈ Icc crest 4) :
    tailClock t ≥ 1/68 ∧ tailClock T ≤ (1/T^2)/4 := by
  have p := crest_pos.trans_le ht.1
  have q : 0 < T := by linarith only [hT]
  rw [tail_formula,tail_formula,div_div]
  constructor
  · rw [ge_iff_le,div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [pow_le_pow_left₀ p.le ht.2 2]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

theorem scale_core (hT : 32 ≤ T) (ht : t ∈ Icc crest 4) :
    scale T t * scaledRate t ≤ 2*(1/T^2) := by
  have p := crest_pos.trans_le ht.1
  have q : 0 < T := by linarith only [hT]
  apply le_of_mul_le_mul_left _ (tail_mem t).1
  rw [mul_left_comm,scaled_exact,mul_comm (scale T t),scale_identity T p]
  apply (small_rate q).trans
  rw [← mul_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have r : 1/68*32 ≤ tailClock t*T := mul_le_mul (core_cover hT ht).1 hT
    (by norm_num) (tail_mem t).1.le
  linarith only [mul_le_mul_of_nonneg_right r (sq_nonneg T),sq_nonneg T]

theorem secular_core (hT : 32 ≤ T) (ht : t ∈ Icc crest 4) :
    rate t*(1-(scale T t)^2) ≤ (clock T-clock t)*(scaledRate t+18*(1/T^2)) := by
  have p := crest_pos.trans_le ht.1
  have q : 0 < T := by linarith only [hT]
  obtain ⟨u,v⟩ := core_cover hT ht
  have e := time_small hT
  have i : 1/72 ≤ clock T-clock t := by linarith only [lag_identity t T,u,v,e]
  have s := mul_le_of_le_one_right (tail_mem T).1.le (scaled_range p.le).2
  have z := mul_le_mul_of_nonneg_right i (time_error hT).1.le
  have r := mul_nonneg (rate_pos p).le (sq_nonneg (scale T t))
  have k := mul_le_mul_of_nonneg_right (lag_identity t T).le (scaled_range p.le).1
  rw [scaled_exact] at k
  linarith only [s,k,z,v,r]

end Core

section Slack

theorem strain_lower (h : 1 ≤ B) (hT : 32 ≤ T) (ht : t ∈ Icc crest 4)
    (hm : m ∈ Icc (0:ℝ) (1/T^2)) :
    tailClock t * (stake B t-4*(1/T^2)) ≤ strain B (clock T-clock t) (scale T t) m (rate t) := by
  have p := crest_pos.trans_le ht.1
  have i : t ∈ Icc crest T := Icc_subset_Icc_right (show (4:ℝ) ≤ T by linarith only [hT]) ht
  have d := lag_range i
  have g := (tail_mem t).2
  have b := loss_range h (Icc_subset_Icc_right g d)
  have k : loss B (tailClock t) - loss B (clock T-clock t) ≤ 1/T^2 := by
    apply (loss_step h d g).trans
    linarith only [lag_identity t T,(core_cover hT ht).2,(time_error hT).1]
  have l := strain_floor (scaled_range p.le) (scale_range i) (scale_core hT ht) b k hm
    ((time_error hT).2.trans (by norm_num : (1:ℝ)/8 ≤ 1/2))
  rw [strain,stake,← scaled_exact t]
  linarith only [mul_le_mul_of_nonneg_left l (tail_mem t).1.le]

theorem stake_tail (h : 1 ≤ B) (ht : 4 ≤ t) : stake B t ≤ 9/16 := by
  have p : 0 < t := by linarith only [ht]
  have x : scaledRate t ≤ 1/2 :=
    (scaled_decay p).trans ((div_le_iff₀ p).mpr (by linarith only [ht]))
  have q := loss_range h (Ioc_subset_Icc_self (tail_mem t))
  unfold stake
  linarith only [mul_le_mul_of_nonneg_right x (add_nonneg zero_le_one q.1),q.2]

theorem core_slack (h : 1 ≤ B) (ht : crest ≤ t) (hc : 0 ≤ c) (he : 0 ≤ e)
    (ec : c = longConstant B - 48*e) :
    c * (stake B t + 18*e) + 2*e ≤ budget t := by
  have z := long_range h
  have j := (long_greatest h).1.2 t ht
  have p : 0 < longConstant B := by linarith only [z.1]
  have a : 40*longConstant B ≤ 48*budget t := by linarith only [z.2,(budget_mem t).1]
  have b : c ≤ 2 := by linarith only [ec,he,z.2]
  have k : c*stake B t + 40*e ≤ budget t := by
    apply le_of_mul_le_mul_left _ p
    linarith only [mul_le_mul_of_nonneg_left j hc,mul_le_mul_of_nonneg_left a he,
      congrArg (· * budget t) ec]
  linarith only [k,he,mul_le_mul_of_nonneg_right b he]

theorem tail_slack (h : 1 ≤ B) (hT : 32 ≤ T) (ht : 4 ≤ t) (hc : 0 ≤ c)
    (u : c ≤ 2) : c * (stake B t + 6/T) + 2*(1/T^2) ≤ budget t := by
  have p : 0 < T := by linarith only [hT]
  have e : 6/T ≤ 3/16 := (div_le_iff₀ p).mpr (by linarith only [hT])
  have j : stake B t + 6/T ≤ 3/4 := by linarith only [stake_tail h ht,e]
  linarith only [mul_le_mul_of_nonneg_left j hc,u,(time_error hT).2,(budget_mem t).1]

theorem slack (h : 1 ≤ B) (hT : 32 ≤ T) (ht : t ∈ Icc crest T)
    (hc : 0 ≤ c) (ec : c = longConstant B - 48*(1/T^2)) (m : ℝ) :
    c * strain B (clock T-clock t) (scale T t) m (rate t) +
      2*(clock T-clock t)*(1/T^2) ≤ (clock T-clock t)*budget t := by
  have d := (lag_range ht).1
  rcases le_total t 4 with q|q
  · have i := strain_upper h ht m (secular_core hT ⟨ht.1,q⟩)
    have k := core_slack h ht.1 hc (time_error hT).1.le ec
    linarith only [mul_le_mul_of_nonneg_left i hc,mul_le_mul_of_nonneg_left k d]
  · have u : c ≤ 2 := by linarith only [ec,(time_error hT).1,(long_range h).2]
    have i := strain_upper h ht m (secular ht)
    have k := tail_slack h hT q hc u
    linarith only [mul_le_mul_of_nonneg_left i hc,mul_le_mul_of_nonneg_left k d]

end Slack

section Sharp

def scaledCutoff (B T : ℝ) := cutoff B T / rate T

theorem scaled_pos (h : 1 ≤ B) (hl : 1 < T) : 0 < scaledCutoff B T :=
  div_pos (cutoff_positive h hl) (rate_pos (one_pos.trans hl))

theorem scaled_eq (B : ℝ) (hT : 0 < T) : cutoff B T = scaledCutoff B T * rate T :=
  (div_mul_cancel₀ _ (rate_pos hT).ne').symm

theorem scaled_lower (h : 1 ≤ B) (hT : 32 ≤ T) :
    longConstant B - 48*(1/T^2) ≤ scaledCutoff B T := by
  have hl : 1 < T := by linarith only [hT]
  have p := rate_pos (one_pos.trans hl)
  have x := time_error hT
  set c := longConstant B - 48*(1/T^2) with ec
  clear_value c
  rcases le_total c 0 with k|k
  · exact k.trans (scaled_pos h hl).le
  have z : c ≤ 2 := by linarith only [ec,(long_range h).2,x.1]
  have f := candidate_cap hT z
  have v := mul_nonneg k p.le
  have a : c * rate T ∈ Icc (0:ℝ) (1/T^2) := ⟨v,f.trans (critical_decay hl)⟩
  rw [scaledCutoff,le_div_iff₀ p]
  refine (greatest h hl).2 ⟨⟨v,f⟩,fun _ t ht => ?_⟩
  apply (normalized h ht _ c rfl).mpr
  have j := slack h hT ht k ec (c*rate T)
  have i := remainder_upper (Icc_subset_Icc_right (tail_mem t).2 (lag_range ht))
    (Ioc_subset_Icc_self (scale_range ht)) a x.2
  rw [add_comm]
  exact (add_le_add le_rfl i).trans (j.trans (leading_lower (lag_range ht)))

theorem core_bound (h : 1 ≤ B) (hT : 32 ≤ T) (ht : t ∈ Icc crest 4) :
    scaledCutoff B T * (stake B t-4*(1/T^2)) ≤ budget t := by
  have hl : 1 < T := by linarith only [hT]
  have p := scaled_pos h hl
  have i : t ∈ Icc crest T := Icc_subset_Icc_right (show (4:ℝ) ≤ T by linarith only [hT]) ht
  have x := (greatest h hl).1.2 (turn_small.trans_le hT) t i
  have y := (normalized h i _ _ (scaled_eq B (one_pos.trans hl))).mp x
  have m := cutoff_positive h hl
  have g := (cutoff_bounds h hl).2.trans (critical_decay hl)
  have n := strain_lower h hT ht ⟨m.le,g⟩
  have q := (lag_range i).1
  have r := (scale_range i).1
  have u : 0 ≤ remainder (clock T-clock t) (scale T t) (cutoff B T) := by
    unfold remainder
    positivity
  apply le_of_mul_le_mul_left _ (tail_mem t).1
  linarith only [u,y,mul_le_mul_of_nonneg_left n p.le,leading_upper (lag_range i)]

theorem scaled_cap (h : 1 ≤ B) (hT : 32 ≤ T) : scaledCutoff B T ≤ 2 := by
  have hl : 1 < T := by linarith only [hT]
  have v := core_bound h hT ⟨crest_small.le,by norm_num⟩
  have g := (loss_range h (Ioc_subset_Icc_self (tail_mem 1))).1
  have a : stake B 1 ≥ 1 := by
    rw [stake,show scaledRate 1 = 1 by norm_num [scaledRate]]
    linarith only [g]
  have b : budget 1 = 31/16 := by norm_num [budget,tail_formula]
  have e := time_small hT
  have k : 31/32 ≤ stake B 1-4*(1/T^2) := by linarith only [a,e]
  linarith only [v,b,mul_le_mul_of_nonneg_left k (scaled_pos h hl).le]

theorem scaled_upper (h : 1 ≤ B) (hT : 32 ≤ T) :
    scaledCutoff B T ≤ longConstant B + 16*(1/T^2) := by
  have hl : 1 < T := by linarith only [hT]
  have p := scaled_pos h hl
  have q := scaled_cap h hT
  have e := (time_error hT).1
  rw [← sub_le_iff_le_add]
  rcases le_total (scaledCutoff B T - 16*(1/T^2)) 0 with a|a
  · exact a.trans (by linarith only [(long_range h).1])
  refine (long_greatest h).2 ⟨a,fun t ht => ?_⟩
  rcases le_total (stake B t) (1/2) with u|u
  · linarith only [mul_le_mul_of_nonneg_left u a,e,q,(budget_mem t).1]
  rcases le_total t 4 with v|v
  · have j := core_bound h hT ⟨ht,v⟩
    linarith only [j,mul_le_mul_of_nonneg_left q e.le,mul_le_mul_of_nonneg_left u e.le]
  linarith only [mul_le_mul_of_nonneg_left (stake_tail h v) a,e,q,(budget_mem t).1]

theorem scaled_error (h : 1 ≤ B) (hT : 32 ≤ T) :
    |scaledCutoff B T - longConstant B| ≤ 48/T^2 := by
  rw [abs_le,show (48:ℝ)/T^2 = 48*(1/T^2) by ring]
  constructor <;> linarith only [scaled_lower h hT,scaled_upper h hT,(time_error hT).1]

end Sharp

section Errors

theorem cubic_rate (hT : 0 < T) : 1/2-1/T^2 ≤ T^3*rate T ∧ T^3*rate T ≤ 1/2 := by
  constructor
  · rw [rate,← mul_div_assoc,le_div_iff₀ (by positivity)]
    field_simp
    rw [div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg T]
  · have x := mul_le_mul_of_nonneg_left (small_rate hT) (pow_pos hT 3).le
    exact x.trans_eq (by field_simp; ring)

theorem cubic_range (h : 1 ≤ B) (hT : 32 ≤ T) :
    T^3*cutoff B T ∈ Ioc (0:ℝ) 1 := by
  have hl : 1 < T := by linarith only [hT]
  have p := one_pos.trans hl
  refine ⟨mul_pos (pow_pos p 3) (cutoff_positive h hl),?_⟩
  rw [scaled_eq B p]
  linarith only [mul_le_mul (scaled_cap h hT) (cubic_rate p).2
    (mul_pos (pow_pos p 3) (rate_pos p)).le (by norm_num : (0:ℝ) ≤ 2)]

theorem cubic_error (h : 1 ≤ B) (hT : 32 ≤ T) :
    |T^3*cutoff B T - longConstant B/2| ≤ 26/T^2 := by
  have hl : 1 < T := by linarith only [hT]
  have p := one_pos.trans hl
  have a := scaled_pos h hl
  have b := scaled_cap h hT
  have e := (time_error hT).1
  obtain ⟨u,v⟩ := cubic_rate p
  rw [scaled_eq B p,abs_le,show (26:ℝ)/T^2=26*(1/T^2) by ring]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left u a.le,mul_le_mul_of_nonneg_left b e.le,scaled_lower h hT]
  · linarith only [mul_le_mul_of_nonneg_left v a.le,scaled_upper h hT,e]

theorem log_loss (hu : 0 ≤ u) :
    Real.log (1+u) ∈ Icc (u-u^2) u := by
  have p : 0 < 1+u := by positivity
  refine ⟨?_,by linarith only [Real.log_le_sub_one_of_pos p]⟩
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos p)
  rw [le_sub_comm,inv_le_iff_one_le_mul₀ p]
  linarith only [pow_nonneg hu 3]

theorem signal_loss (h : 1 ≤ B) (m : ℝ) : signal B m = Real.log (1 + loss B m) := by
  have p := one_pos.trans_le h
  rw [signal,rise,loss,product,product,increment]
  congr 1
  ring_nf
  field_simp

theorem loss_square (h : 1 ≤ B) (hm : m ∈ Icc (0:ℝ) (1/4)) :
    B*(B+1)*signal B m ∈ Icc (m^2-2*m^4) (m^2) := by
  have p := one_pos.trans_le h
  have q : 0 < B*(B+1) := by positivity
  have a : B*(B+1)*loss B m = increment m := mul_div_cancel₀ _ q.ne'
  have k : increment m ≤ m^2 := by
    unfold increment
    linarith only [sq_nonneg (m^2)]
  have i := (loss_range h hm).1
  have j : loss B m ≤ m^2 :=
    (le_mul_of_one_le_left i (by linarith only [product_base h] : 1 ≤ B*(B+1))).trans (a.le.trans k)
  have v := mul_le_mul (a.le.trans k) j i (sq_nonneg m)
  obtain ⟨s,t⟩ := log_loss i
  rw [signal_loss h]
  unfold increment at a
  constructor <;> linarith only [a,v,mul_le_mul_of_nonneg_left s q.le,
    mul_le_mul_of_nonneg_left t q.le,sq_nonneg (m^2)]

end Errors

section Six

theorem cubic_square (h : 1 ≤ B) (hT : 32 ≤ T) :
    |T^6*(cutoff B T)^2 - (longConstant B)^2/4| ≤ 52*(1/T^2) := by
  obtain ⟨p,q⟩ := cubic_range h hT
  obtain ⟨u,v⟩ := long_range h
  have f : |T^3*cutoff B T + longConstant B/2| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith only [p,q,u,v]
  rw [show T^6*(cutoff B T)^2 - (longConstant B)^2/4 =
    (T^3*cutoff B T - longConstant B/2)*(T^3*cutoff B T + longConstant B/2) by ring,abs_mul]
  exact (mul_le_mul (cubic_error h hT) f (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem fourth_error (h : 1 ≤ B) (hT : 32 ≤ T) : T^6*(cutoff B T)^4 ≤ 1/T^2 := by
  have hl : 1 < T := by linarith only [hT]
  have k := cutoff_positive h hl
  have l := ((cutoff_bounds h hl).2.trans (critical_decay hl))
  have a : (cutoff B T)^2 ≤ 1/T^2 := by
    have j : cutoff B T ≤ 1 := l.trans ((time_error hT).2.trans (by norm_num))
    rw [sq]
    exact (mul_le_of_le_one_left k.le j).trans l
  have y := cubic_range h hT
  have n : (T^3*cutoff B T)^2 ≤ 1 := by simpa using pow_le_pow_left₀ y.1.le y.2 2
  linarith only [mul_le_of_le_one_left (sq_nonneg (cutoff B T)) n,a]

theorem sixth_error (h : 1 ≤ B) (hT : 32 ≤ T) :
    |B*(B+1)*T^6*noiseLimit B T - (longConstant B)^2/8| ≤ 27/T^2 := by
  have hl : 1 < T := by linarith only [hT]
  have m := cutoff_range h hl
  have k := loss_square h (Icc_subset_Icc_right (clock_box T).2 (Ico_subset_Icc_self m))
  have s : 0 ≤ T^6 := by positivity
  obtain ⟨u,v⟩ := abs_le.mp (cubic_square h hT)
  rw [noiseLimit,abs_le,show (27:ℝ)/T^2 = 27*(1/T^2) by ring]
  constructor <;> linarith only [u,v,fourth_error h hT,(time_error hT).1,
    mul_le_mul_of_nonneg_left k.1 s,mul_le_mul_of_nonneg_left k.2 s]

theorem quadratic_squeeze {f : ℝ → ℝ} (k : ℝ)
    (h : ∀ T : ℝ, 32 ≤ T → |f T - c| ≤ k/T^2) :
    Tendsto f atTop (𝓝 c) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).const_div_atTop k)
  filter_upwards [eventually_ge_atTop 32] with T hT
  rw [Real.norm_eq_abs]
  exact h T hT

theorem scaled_limit (h : 1 ≤ B) : Tendsto (scaledCutoff B) atTop (𝓝 (longConstant B)) :=
  quadratic_squeeze 48 fun _ ht => scaled_error h ht

theorem cubic_limit (h : 1 ≤ B) :
    Tendsto (fun T => T^3 * cutoff B T) atTop (𝓝 (longConstant B/2)) :=
  quadratic_squeeze 26 fun _ ht => cubic_error h ht

theorem sixth_limit (h : 1 ≤ B) :
    Tendsto (fun T => T^6 * noiseLimit B T) atTop (𝓝 ((longConstant B)^2/(8*B*(B+1)))) := by
  have p := one_pos.trans_le h
  have k : Tendsto (fun T => B*(B+1)*T^6*noiseLimit B T) atTop (𝓝 ((longConstant B)^2/8)) :=
    quadratic_squeeze 27 fun _ ht => sixth_error h ht
  rw [show (longConstant B)^2/(8*B*(B+1)) = (longConstant B)^2/8/(B*(B+1)) by rw [div_div, mul_assoc]]
  apply (k.div_const (B*(B+1))).congr'
  exact Eventually.of_forall fun T => by field_simp; ring

end Six

section Local

theorem critical_error (hl : 1 < T) :
    T^2*critical T ∈ Icc (1/6 - (1/T^2)/9) (1/6) := by
  have p := one_pos.trans hl
  have q : 0 < 3*T^2-1 := by nlinarith only [hl]
  have g : 0 < 1+T^2 := by positivity
  have a : 1 < T^2 := by nlinarith only [hl]
  have i : 0 < 2*T^2-1 := by linarith only [a]
  have k : 1/6 - T^2*critical T = (2*T^2-1)/(6*(1+T^2)*(3*T^2-1)) := by
    rw [critical_formula hl,clock]
    field_simp
    ring
  constructor
  · rw [sub_le_comm,k,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [a]
  exact sub_nonneg.mp (k.symm ▸ (by positivity : 0 ≤ (2*T^2-1)/(6*(1+T^2)*(3*T^2-1))))

theorem critical_power (hT : 32 ≤ T) :
    T^4*(critical T)^4 ≤ (1/T^2)/216 := by
  have hl : 1 < T := by linarith only [hT]
  have q := (critical_range hl).1
  have g := critical_decay hl
  have i : critical T ≤ 1/6 := g.trans ((time_small hT).trans (by norm_num))
  have j := mul_le_mul i g q.le (by norm_num)
  have k := pow_le_pow_left₀ (mul_nonneg (sq_nonneg T) q.le) (critical_error hl).2 2
  linarith only [mul_le_mul k j (mul_nonneg q.le q.le) (by norm_num)]

theorem local_fourth (h : 1 ≤ B) (hT : 32 ≤ T) :
    B*(B+1)*T^4*threshold B T ∈ Icc (1/72 - (1/T^2)/40) (1/72) := by
  have hl : 1 < T := by linarith only [hT]
  have x := critical_range hl
  have y := loss_square h ⟨x.1.le,x.2.le.trans (clock_box T).2⟩
  have p := critical_error hl
  have i : 0 ≤ 1/6-(1/T^2)/9 := by linarith only [time_small hT]
  have u := pow_le_pow_left₀ i p.1 2
  have v := pow_le_pow_left₀ (i.trans p.1) p.2 2
  rw [threshold]
  have t : 0 ≤ T^4 := by positivity
  constructor <;> linarith only [u,v,critical_power hT,(time_error hT).1,sq_nonneg (1/T^2),
    mul_le_mul_of_nonneg_left y.1 t,mul_le_mul_of_nonneg_left y.2 t]

theorem local_limit (h : 1 ≤ B) :
    Tendsto (fun T => B*(B+1)*T^4*threshold B T) atTop (𝓝 (1/72)) := by
  apply quadratic_squeeze (1/40)
  intro T hT
  rw [abs_le,show (1:ℝ)/40/T^2=1/T^2/40 by ring]
  constructor <;> linarith only [(local_fourth h hT).1,(local_fourth h hT).2,(time_error hT).1]

end Local

section Relative

theorem separation (h : 1 ≤ B) (hT : 32 ≤ T) :
    |T^2*noiseLimit B T/threshold B T - 9*(longConstant B)^2| ≤ 2048/T^2 := by
  have hl : 1 < T := by linarith only [hT]
  have p := one_pos.trans_le h
  have q := one_pos.trans hl
  have t := threshold_pos h hl
  let U := B*(B+1)*T^4*threshold B T
  let V := B*(B+1)*T^6*noiseLimit B T
  let W := (longConstant B)^2
  have r : 0 ≤ W := sq_nonneg _
  have v : W ≤ 4 := by
    have a := long_range h
    unfold W
    linarith only [pow_le_pow_left₀ (by linarith only [a.1] : 0 ≤ longConstant B)
      (by linarith only [a.2] : longConstant B ≤ 2) 2]
  have e := (time_error hT).1
  have u : U ∈ Icc (1/72 - (1/T^2)/40) (1/72) := local_fourth h hT
  have w : 1/73 ≤ U := by linarith only [u.1,time_small hT]
  have y : 0 < U := by linarith only [w]
  have z : |V-W/8| ≤ 27*(1/T^2) := (sixth_error h hT).trans_eq (by ring)
  have i : T^2*noiseLimit B T/threshold B T = V/U := by
    unfold U V
    have x : 0 < B+1 := by positivity
    field_simp
    ring
  change |T^2*noiseLimit B T/threshold B T - 9*W| ≤ 2048/T^2
  clear_value U V W
  rw [i,abs_le,show (2048:ℝ)/T^2 = 2048*(1/T^2) by ring,le_sub_iff_add_le,
    sub_le_iff_le_add,le_div_iff₀ y,div_le_iff₀ y]
  obtain ⟨k,l⟩ := abs_le.mp z
  constructor <;> linarith only [k,l,mul_le_mul_of_nonneg_left w e.le,
    mul_le_mul_of_nonneg_left u.1 r,mul_le_mul_of_nonneg_left u.2 r,
    mul_le_mul_of_nonneg_right v e.le,e]

theorem separation_limit (h : 1 ≤ B) :
    Tendsto (fun T => T^2*noiseLimit B T/threshold B T) atTop
      (𝓝 (9*(longConstant B)^2)) :=
  quadratic_squeeze 2048 fun _ hT => separation h hT

end Relative

end Kasumi.Onset.Power
end

#print axioms Kasumi.Onset.Power.tail_formula
#print axioms Kasumi.Onset.Power.tail_mem
#print axioms Kasumi.Onset.Power.tail_decay
#print axioms Kasumi.Onset.Power.scaled_exact
#print axioms Kasumi.Onset.Power.scaled_range
#print axioms Kasumi.Onset.Power.scaled_decay
#print axioms Kasumi.Onset.Power.product_base
#print axioms Kasumi.Onset.Power.loss_range
#print axioms Kasumi.Onset.Power.loss_step
#print axioms Kasumi.Onset.Power.loss_weight
#print axioms Kasumi.Onset.Power.budget_mem
#print axioms Kasumi.Onset.Power.stake_mem
#print axioms Kasumi.Onset.Power.stake_late
#print axioms Kasumi.Onset.Power.long_start
#print axioms Kasumi.Onset.Power.long_unit
#print axioms Kasumi.Onset.Power.long_greatest
#print axioms Kasumi.Onset.Power.long_range
#print axioms Kasumi.Onset.Power.scale_identity
#print axioms Kasumi.Onset.Power.normalized_identity
#print axioms Kasumi.Onset.Power.normalized
#print axioms Kasumi.Onset.Power.leading_upper
#print axioms Kasumi.Onset.Power.leading_lower
#print axioms Kasumi.Onset.Power.lag_range
#print axioms Kasumi.Onset.Power.lag_identity
#print axioms Kasumi.Onset.Power.sharp_secant
#print axioms Kasumi.Onset.Power.correction
#print axioms Kasumi.Onset.Power.scale_decay
#print axioms Kasumi.Onset.Power.secular
#print axioms Kasumi.Onset.Power.remainder_upper
#print axioms Kasumi.Onset.Power.strain_upper
#print axioms Kasumi.Onset.Power.strain_floor
#print axioms Kasumi.Onset.Power.turn_small
#print axioms Kasumi.Onset.Power.time_small
#print axioms Kasumi.Onset.Power.time_error
#print axioms Kasumi.Onset.Power.critical_decay
#print axioms Kasumi.Onset.Power.small_rate
#print axioms Kasumi.Onset.Power.candidate_cap
#print axioms Kasumi.Onset.Power.core_cover
#print axioms Kasumi.Onset.Power.scale_core
#print axioms Kasumi.Onset.Power.secular_core
#print axioms Kasumi.Onset.Power.strain_lower
#print axioms Kasumi.Onset.Power.stake_tail
#print axioms Kasumi.Onset.Power.core_slack
#print axioms Kasumi.Onset.Power.tail_slack
#print axioms Kasumi.Onset.Power.slack
#print axioms Kasumi.Onset.Power.scaled_pos
#print axioms Kasumi.Onset.Power.scaled_eq
#print axioms Kasumi.Onset.Power.scaled_lower
#print axioms Kasumi.Onset.Power.core_bound
#print axioms Kasumi.Onset.Power.scaled_cap
#print axioms Kasumi.Onset.Power.scaled_upper
#print axioms Kasumi.Onset.Power.scaled_error
#print axioms Kasumi.Onset.Power.cubic_rate
#print axioms Kasumi.Onset.Power.cubic_range
#print axioms Kasumi.Onset.Power.cubic_error
#print axioms Kasumi.Onset.Power.log_loss
#print axioms Kasumi.Onset.Power.signal_loss
#print axioms Kasumi.Onset.Power.loss_square
#print axioms Kasumi.Onset.Power.cubic_square
#print axioms Kasumi.Onset.Power.fourth_error
#print axioms Kasumi.Onset.Power.sixth_error
#print axioms Kasumi.Onset.Power.quadratic_squeeze
#print axioms Kasumi.Onset.Power.scaled_limit
#print axioms Kasumi.Onset.Power.cubic_limit
#print axioms Kasumi.Onset.Power.sixth_limit
#print axioms Kasumi.Onset.Power.critical_error
#print axioms Kasumi.Onset.Power.critical_power
#print axioms Kasumi.Onset.Power.local_fourth
#print axioms Kasumi.Onset.Power.local_limit
#print axioms Kasumi.Onset.Power.separation
#print axioms Kasumi.Onset.Power.separation_limit
