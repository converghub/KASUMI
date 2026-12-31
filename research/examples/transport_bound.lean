import trigger
import carrier
import EvolveDelay
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! Uniform and trajectory-wise error bounds for the two-carrier
exchange law with positive regularization. The raw transfer may have
either sign, cross the activation threshold, or enter saturation.
The scalar comparison uses cumulative absolute residuals. The PDE
statement uses all constituent rows on their actual portions of a
moving tube and permits a nonzero initial error. The least gain for
that combined budget is already forced by exact perturbed solutions. -/

noncomputable section
namespace Kasumi.TransportBound
open Set Coupled General

section Transform

/-- The unconstrained exchange branch, extended linearly to the left. -/
def lift (δ z : ℝ) := 2*δ*z + Evolve.start z

/-- The inverse stays differentiable even at a zero crossing. -/
def phase (δ y : ℝ) := y / (δ + Real.sqrt (δ^2 + max y 0))

def slope (δ z : ℝ) := 2*(δ + max z 0)

variable {δ a u y z : ℝ}

theorem slope_pos (hd : 0 < δ) (z : ℝ) : 0 < slope δ z :=
  mul_pos zero_lt_two (add_pos_of_pos_of_nonneg hd (le_max_right _ _))

theorem slope_mono (δ : ℝ) : Monotone (slope δ) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (add_le_add le_rfl (max_le_max h le_rfl)) zero_le_two

theorem lift_rate (δ z : ℝ) : HasDerivAt (lift δ) (slope δ z) z := by
  refine (((hasDerivAt_id' z).const_mul (2*δ)).add (Evolve.start_rate z)).congr_deriv ?_
  unfold slope
  ring

theorem lift_c1 (δ : ℝ) : ContDiff ℝ 1 (lift δ) :=
  (contDiff_const.mul contDiff_id).add Evolve.start_smooth

theorem lift_strict (hd : 0 < δ) : StrictMono (lift δ) := by
  intro y z h
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h (by positivity : 0 < 2*δ))
    (pow_le_pow_left₀ (le_max_right y 0) (max_le_max h.le le_rfl) 2)

theorem lift_nonpos (δ : ℝ) (hz : z ≤ 0) : lift δ z = 2*δ*z := by
  simp [lift,Evolve.start,max_eq_right hz]

theorem lift_nonneg (δ : ℝ) (hz : 0 ≤ z) : lift δ z = 2*δ*z + z^2 := by
  simp [lift,Evolve.start,max_eq_left hz]

theorem lift_zero (δ : ℝ) : lift δ 0 = 0 := by simp [lift,Evolve.start]

theorem phase_nonpos (hd : 0 < δ) (hy : y ≤ 0) : phase δ y = y/(2*δ) := by
  simp [phase,max_eq_right hy,Real.sqrt_sq hd.le,two_mul]

theorem phase_nonneg (hd : 0 < δ) (hy : 0 ≤ y) :
    phase δ y = Real.sqrt (δ^2+y)-δ := by
  rw [phase,max_eq_left hy,div_eq_iff (by positivity)]
  linarith only [Real.sq_sqrt (add_nonneg (sq_nonneg δ) hy)]

theorem phase_cont (hd : 0 < δ) : Continuous (phase δ) :=
  continuous_id.div (continuous_const.add (continuous_const.add
    (continuous_id.max continuous_const)).sqrt) (fun _ => ne_of_gt (by positivity))

theorem lift_phase (hd : 0 < δ) (y : ℝ) : lift δ (phase δ y) = y := by
  rcases le_total y 0 with h|h
  · rw [phase_nonpos hd h,lift_nonpos _ (div_nonpos_of_nonpos_of_nonneg h (by positivity)),
      mul_div_cancel₀ _ (by positivity)]
  have g : δ ≤ Real.sqrt (δ^2+y) :=
    (Real.sqrt_sq hd.le).symm.le.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right h))
  rw [phase_nonneg hd h,lift_nonneg _ (sub_nonneg.mpr g)]
  linarith only [Real.sq_sqrt (add_nonneg (sq_nonneg δ) h)]

theorem phase_lift (hd : 0 < δ) (z : ℝ) : phase δ (lift δ z) = z :=
  (lift_strict hd).injective (lift_phase hd _)

theorem phase_strict (hd : 0 < δ) : StrictMono (phase δ) := by
  intro y z h
  rw [← (lift_strict hd).lt_iff_lt,lift_phase hd,lift_phase hd]
  exact h

theorem phase_zero (δ : ℝ) : phase δ 0 = 0 := by simp [phase]

theorem phase_rate (hd : 0 < δ) (y : ℝ) :
    HasDerivAt (phase δ) (slope δ (phase δ y))⁻¹ y :=
  HasDerivAt.of_local_left_inverse (phase_cont hd).continuousAt
    (lift_rate δ _) (slope_pos hd _).ne' (Filter.Eventually.of_forall (lift_phase hd))

theorem phase_deriv (hd : 0 < δ) {f : ℝ → ℝ} {v s : ℝ} (h : HasDerivAt f v s) :
    HasDerivAt (fun t => phase δ (f t)) (v / slope δ (phase δ (f s))) s :=
  ((phase_rate hd _).comp s h).congr_deriv (by rw [div_eq_mul_inv,mul_comm])

end Transform

section Compare

variable {δ T : ℝ} {a v y r M f : ℝ → ℝ}

theorem shape_slope (hd : 0 < δ) (y : ℝ) :
    2*Trigger.shape δ y = slope δ (phase δ y) * Trigger.cut y := by
  rw [Trigger.shape,← mul_assoc]
  rcases le_total (1/2) y with h|h
  · rw [Trigger.cut_stopped h,mul_zero,mul_zero]
  have he : Trigger.active y = max y 0 := min_eq_right (max_le
    (by linarith only [h]) zero_le_one)
  rw [Trigger.root,he,slope]
  rcases le_total y 0 with hn|hn
  · have ho : phase δ y ≤ 0 := ((phase_strict hd).monotone hn).trans_eq (phase_zero δ)
    rw [max_eq_right hn,max_eq_right ho,add_zero,add_zero,Real.sqrt_sq hd.le]
  have ho : 0 ≤ phase δ y := (phase_zero δ).symm.trans_le ((phase_strict hd).monotone hn)
  rw [max_eq_left hn,max_eq_left ho,phase_nonneg hd hn]
  ring

/-- A comparison principle which needs the derivative sign only on
the part of the interval where the proposed inequality fails. -/
theorem barrier {g : ℝ → ℝ} (ht : 0 ≤ T)
    (h : ∀ t ∈ Icc 0 T, HasDerivAt f (g t) t)
    (h0 : 0 ≤ f 0) (hb : ∀ t ∈ Icc 0 T, f t < 0 → 0 ≤ g t) : 0 ≤ f T := by
  let F := fun t => Evolve.start (-f t)
  let G := fun t => 2 * max (-f t) 0 * (-g t)
  have d (t) (hs : t ∈ Icc 0 T) : HasDerivAt F (G t) t :=
    (Evolve.start_rate _).comp t (h t hs).neg
  have e : AntitoneOn F (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t hs => (d t hs).continuousAt.continuousWithinAt)
      (fun t hs => (d t (interior_subset hs)).hasDerivWithinAt) (fun t hs => ?_)
    rcases lt_or_ge (f t) 0 with hn|hn
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two (le_max_right _ _))
        (neg_nonpos.mpr (hb t (interior_subset hs) hn))
    simp [G,max_eq_right (neg_nonpos.mpr hn)]
  have m := e (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  by_contra! hneg
  simp [F,Evolve.start,max_eq_right (neg_nonpos.mpr h0),
    max_eq_left (neg_nonneg.mpr hneg.le)] at m
  exact hneg.ne m

structure Clock (T : ℝ) (a v : ℝ → ℝ) : Prop where
  zero : a 0 = 0
  box : ∀ t ∈ Icc 0 T, a t ∈ Icc (0:ℝ) (1/4)
  speed : ∀ t ∈ Icc 0 T, 0 ≤ v t
  da : ∀ t ∈ Icc 0 T, HasDerivAt a (v t) t

def Trace (δ T : ℝ) (v y r : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivAt y (2*v t*Trigger.shape δ (y t)+r t) t

/-- M is a cumulative disturbance budget, allowing both an inexact
initial value and a nonuniform bound on the signed defect. -/
structure Budget (T : ℝ) (y r M f : ℝ → ℝ) : Prop where
  start : |y 0| ≤ M 0
  dM : ∀ s ∈ Icc 0 T, HasDerivAt M (f s) s
  bound : ∀ s ∈ Icc 0 T, |r s| ≤ f s

namespace Budget

theorem nonneg (h : Budget T y r M f) {s : ℝ} (hs : s ∈ Icc 0 T) :
    0 ≤ M s := by
  have m : MonotoneOn M (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t h' => (h.dM t h').continuousAt.continuousWithinAt)
      (fun t h' => (h.dM t (interior_subset h')).hasDerivWithinAt)
      (fun t h' => (abs_nonneg _).trans (h.bound t (interior_subset h')))
  exact ((abs_nonneg _).trans h.start).trans
    (m (left_mem_Icc.mpr (hs.1.trans hs.2)) hs hs.1)

end Budget

theorem phase_trace (hd : 0 < δ) (h : Trace δ T v y r) (s : ℝ) (hs : s ∈ Icc 0 T) :
    HasDerivAt (fun t => phase δ (y t))
      (v s * Trigger.cut (y s) + r s / slope δ (phase δ (y s))) s := by
  refine (phase_deriv hd (h s hs)).congr_deriv ?_
  rw [add_div,show 2*v s*Trigger.shape δ (y s) =
    v s*Trigger.cut (y s)*slope δ (phase δ (y s)) by
      rw [show 2*v s*Trigger.shape δ (y s) = v s*(2*Trigger.shape δ (y s)) by ring,
        shape_slope hd]
      ring, mul_div_cancel_right₀ _ (slope_pos hd _).ne']

end Compare

section Envelope

variable {δ T : ℝ} {a v y r M f : ℝ → ℝ}

theorem lift_small {s : ℝ} (hu : δ ≤ 1/4) (h : s ∈ Icc (0:ℝ) (1/4)) :
    lift δ s ≤ 3/16 := by
  rw [lift_nonneg δ h.1]
  nlinarith only [h.1,h.2,mul_le_mul_of_nonneg_right hu h.1]

theorem lower (hd : 0 < δ) (hu : δ ≤ 1/4)
    (ht : 0 ≤ T) (c : Clock T a v) (h : Trace δ T v y r) (b : Budget T y r M f) :
    lift δ (a T - M T/(2*δ)) ≤ y T := by
  have hk : 0 < 2*δ := by positivity
  have z := (abs_nonneg _).trans b.start
  have bz : a 0 - M 0/(2*δ) ≤ phase δ (y 0) := by
    rw [c.zero,zero_sub,← neg_div,← phase_nonpos hd (neg_nonpos.mpr z)]
    exact (phase_strict hd).monotone (abs_le.mp b.start).1
  have g : 0 ≤ phase δ (y T) - (a T - M T/(2*δ)) := by
    refine barrier (f := fun t => phase δ (y t) - (a t - M t/(2*δ))) ht
      (fun t hs => (phase_trace hd h t hs).sub
      ((c.da t hs).sub ((b.dM t hs).div_const (2*δ)))) (sub_nonneg.mpr bz) ?_
    intro s hs he
    have hm := div_nonneg (b.nonneg hs) hk.le
    have ls : phase δ (y s) ≤ a s := (sub_neg.mp he).le.trans (sub_le_self _ hm)
    have ly := (lift_strict hd).monotone ls
    rw [lift_phase hd] at ly
    have e := Trigger.cut_active ((ly.trans (lift_small hu (c.box s hs))).trans (by norm_num))
    have k : 2*δ ≤ slope δ (phase δ (y s)) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (le_max_right _ _)) zero_le_two
    have q := (div_le_div_of_nonneg_right (neg_le_abs (r s)) (slope_pos hd _).le).trans
      ((div_le_div_of_nonneg_left (abs_nonneg _) hk k).trans
      (div_le_div_of_nonneg_right (b.bound s hs) hk.le))
    rw [neg_div] at q
    rw [e,mul_one]
    linarith only [q]
  exact ((lift_strict hd).monotone (sub_nonneg.mp g)).trans_eq (lift_phase hd _)

theorem upper (hd : 0 < δ) (ht : 0 ≤ T)
    (c : Clock T a v) (h : Trace δ T v y r) (b : Budget T y r M f) :
    y T ≤ lift δ (a T + phase δ (M T)) := by
  have bz : phase δ (y 0) ≤ a 0 + phase δ (M 0) := by
    rw [c.zero,zero_add]
    exact (phase_strict hd).monotone (abs_le.mp b.start).2
  have g : 0 ≤ a T + phase δ (M T) - phase δ (y T) := by
    refine barrier (f := fun t => a t + phase δ (M t) - phase δ (y t)) ht
      (fun t hs => ((c.da t hs).add (phase_deriv hd (b.dM t hs))).sub
      (phase_trace hd h t hs)) (sub_nonneg.mpr bz) ?_
    intro s hs he
    have ly : phase δ (M s) ≤ phase δ (y s) :=
      (le_add_of_nonneg_left (c.box s hs).1).trans (sub_neg.mp he).le
    have k := slope_mono δ ly
    have q := (div_le_div_of_nonneg_right (le_abs_self (r s)) (slope_pos hd _).le).trans
      ((div_le_div_of_nonneg_left (abs_nonneg _) (slope_pos hd _) k).trans
      (div_le_div_of_nonneg_right (b.bound s hs) (slope_pos hd _).le))
    exact sub_nonneg.mpr (add_le_add
      (mul_le_of_le_one_right (c.speed s hs) (Trigger.cut_bin _).2) q)
  exact (lift_phase hd _).symm.trans_le ((lift_strict hd).monotone (sub_nonneg.mp g))

def span (δ a m : ℝ) :=
  Icc (lift δ (a-m/(2*δ))) (lift δ (a+phase δ m))

theorem bracket (hd : 0 < δ) (hu : δ ≤ 1/4)
    (ht : 0 ≤ T) (c : Clock T a v) (h : Trace δ T v y r) (b : Budget T y r M f) :
    y T ∈ span δ (a T) (M T) :=
  ⟨lower hd hu ht c h b,upper hd ht c h b⟩

theorem span_mono {s m n : ℝ} (hd : 0 < δ) (h : m ≤ n) :
    span δ s m ⊆ span δ s n :=
  Icc_subset_Icc ((lift_strict hd).monotone (sub_le_sub_left
    (div_le_div_of_nonneg_right h (by positivity)) s))
    ((lift_strict hd).monotone (add_le_add le_rfl ((phase_strict hd).monotone h)))

end Envelope

section Linear

variable {δ a m x : ℝ}

/-- Local gain on a trajectory with accumulated clock a. -/
def gain (δ a : ℝ) := 1 + a/δ

theorem gain_scale (hd : 0 < δ) (a m : ℝ) :
    gain δ a * m = m + 2*a*(m/(2*δ)) := by
  unfold gain
  field_simp
  ring

theorem deficit (hd : 0 < δ) (ha : 0 ≤ a) (m : ℝ) :
    lift δ a - lift δ (a - m/(2*δ)) ≤ gain δ a * m := by
  rw [gain_scale hd,lift_nonneg δ ha,lift, Evolve.start]
  have h : 2*δ*(m/(2*δ)) = m := mul_div_cancel₀ _ (by positivity)
  set s := m/(2*δ)
  rcases le_total 0 (a-s) with k|k
  · rw [max_eq_left k]
    linarith only [h,sq_nonneg s]
  rw [max_eq_right k]
  nlinarith only [h,mul_nonpos_of_nonneg_of_nonpos ha k,sq_nonneg a]

theorem excess (hd : 0 < δ) (ha : 0 ≤ a) (hm : 0 ≤ m) :
    lift δ (a + phase δ m) - lift δ a = m + 2*a*phase δ m := by
  have h : 0 ≤ phase δ m := (phase_zero δ).symm.trans_le ((phase_strict hd).monotone hm)
  have g := lift_phase hd m
  rw [lift_nonneg δ h] at g
  rw [lift_nonneg δ (add_nonneg ha h),lift_nonneg δ ha]
  linarith only [g]

theorem excess_le (hd : 0 < δ) (ha : 0 ≤ a) (hm : 0 ≤ m) :
    lift δ (a + phase δ m) - lift δ a ≤ gain δ a * m := by
  have h : 0 ≤ phase δ m := (phase_zero δ).symm.trans_le ((phase_strict hd).monotone hm)
  have g := lift_phase hd m
  rw [lift_nonneg δ h] at g
  rw [gain_scale hd,excess hd ha hm]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (le_div_iff₀ (by positivity)).mpr (by linarith only [g,sq_nonneg (phase δ m)])

theorem linear (hd : 0 < δ) (ha : 0 ≤ a) (hm : 0 ≤ m)
    (h : x ∈ span δ a m) : |x - lift δ a| ≤ gain δ a * m :=
  abs_sub_le_iff.mpr ⟨(sub_le_sub_right h.2 _).trans (excess_le hd ha hm),
    (sub_le_sub_left h.1 _).trans (deficit hd ha m)⟩

theorem gain_mono (hd : 0 < δ) : Monotone (gain δ) :=
  fun _ _ h => add_le_add le_rfl (div_le_div_of_nonneg_right h hd.le)

end Linear

section Reach

variable {δ T : ℝ} {a v y r M f : ℝ → ℝ}

variable {m x : ℝ}

/-- All terminal transfers with cumulative initial-plus-defect cost at most m. -/
def reach (δ T : ℝ) (v : ℝ → ℝ) (m : ℝ) :=
  {x : ℝ | ∃ y r M f, Trace δ T v y r ∧ Budget T y r M f ∧ M T ≤ m ∧ y T = x}

theorem contained (hd : 0 < δ) (hu : δ ≤ 1/4)
    (ht : 0 ≤ T) (c : Clock T a v) (m : ℝ) :
    reach δ T v m ⊆ span δ (a T) m := by
  rintro _ ⟨y,r,M,f,h,b,hm,rfl⟩
  exact span_mono hd hm (bracket hd hu ht c h b)

theorem clock_rise (c : Clock T a v) : MonotoneOn a (Icc 0 T) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun s hs => (c.da s hs).continuousAt.continuousWithinAt)
    (fun s hs => (c.da s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs => c.speed s (interior_subset hs))

theorem active_slope (hd : 0 < δ) {z : ℝ} (h : lift δ z ≤ 1/4) :
    2*Trigger.shape δ (lift δ z) = slope δ z := by
  rw [shape_slope hd,Trigger.cut_active h,mul_one,phase_lift hd]

theorem shifted (hd : 0 < δ) (c : Clock T a v) (z : ℝ)
    (hz : lift δ (a T+z) ≤ 1/4) :
    Trace δ T v (fun t => lift δ (a t+z)) 0 := by
  intro t ht
  have hs := ((lift_strict hd).monotone
    (add_le_add (clock_rise c ht (right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2) (le_refl z))).trans hz
  refine ((lift_rate δ _).comp t ((c.da t ht).add_const z)).congr_deriv ?_
  simp only [Pi.zero_apply,add_zero,← active_slope hd hs]
  ring

theorem shift_reaches (hd : 0 < δ) (c : Clock T a v)
    (z : ℝ) (hz : lift δ (a T+z) ≤ 1/4) (hm : |lift δ z| ≤ m) :
    lift δ (a T+z) ∈ reach δ T v m := by
  refine ⟨_,_,fun _ => m,0,shifted hd c z hz,⟨?_,fun t _ => hasDerivAt_const t _,
    fun _ _ => (abs_zero (α := ℝ)).le⟩,le_rfl,rfl⟩
  simpa only [c.zero,zero_add] using hm

/-- Up to the onset of saturation, every value in the bracket is
attained by changing the initial value alone. -/
theorem attain (hd : 0 < δ) (c : Clock T a v) (hm : 0 ≤ m)
    (hx : x ∈ span δ (a T) m) (hz : x ≤ 1/4) :
    x ∈ reach δ T v m := by
  let z := phase δ x - a T
  have e : lift δ (a T + z) = x := by simp [z,lift_phase hd]
  have lo : a T + phase δ (-m) ≤ phase δ x := by
    rw [phase_nonpos hd (neg_nonpos.mpr hm),neg_div,← sub_eq_add_neg]
    exact (lift_strict hd).le_iff_le.mp (hx.1.trans_eq (lift_phase hd _).symm)
  have hi : phase δ x ≤ a T + phase δ m :=
    (lift_strict hd).le_iff_le.mp ((lift_phase hd _).trans_le hx.2)
  rw [← e]
  refine shift_reaches hd c z (e.trans_le hz) (abs_le.mpr ⟨?_,?_⟩)
  · exact (lift_phase hd (-m)).symm.trans_le ((lift_strict hd).monotone
      (show phase δ (-m) ≤ z by unfold z;linarith only [lo]))
  exact ((lift_strict hd).monotone
    (show z ≤ phase δ m by unfold z;linarith only [hi])).trans_eq (lift_phase hd _)

theorem exact_span (hd : 0 < δ) (hu : δ ≤ 1/4)
    (ht : 0 ≤ T) (c : Clock T a v) (hm : 0 ≤ m)
    (hs : lift δ (a T+phase δ m) ≤ 1/4) :
    reach δ T v m = span δ (a T) m :=
  Subset.antisymm (contained hd hu ht c m) (fun _ h => attain hd c hm h (h.2.trans hs))

theorem least (hd : 0 < δ) (hu : δ ≤ 1/4)
    (ht : 0 ≤ T) (c : Clock T a v) (hm : 0 ≤ m) :
    IsLeast (reach δ T v m) (lift δ (a T-m/(2*δ))) := by
  refine ⟨?_,fun _ h => (contained hd hu ht c m h).1⟩
  have he := (lift_strict hd).monotone
    (sub_le_self (a T) (div_nonneg hm (show 0 ≤ 2*δ by positivity)))
  have h := he.trans (lift_small hu (c.box T (right_mem_Icc.mpr ht)))
  rw [sub_eq_add_neg,← neg_div,← phase_nonpos hd (neg_nonpos.mpr hm)] at h ⊢
  exact shift_reaches hd c _ (h.trans (by norm_num)) (by rw [lift_phase hd,abs_neg,abs_of_nonneg hm])

end Reach

section Optimal

variable {δ T : ℝ} {a v y r M f : ℝ → ℝ}

variable {m L : ℝ}

/-- The error amplification factor cannot be reduced even for exact
dynamics with an uncertain initial state. -/
theorem sharp_gain (hd : 0 < δ) {s : ℝ} (hs : 0 ≤ s)
    {B : ℝ} (hB : 0 < B) (h : ∀ m ∈ Ioc (0:ℝ) B, lift δ s - lift δ (s - m/(2*δ)) ≤ L*m) :
    gain δ s ≤ L := by
  rcases hs.eq_or_lt with he|he
  · subst s
    have k := h B (right_mem_Ioc.mpr hB)
    rw [lift_zero,zero_sub,zero_sub,lift_nonpos δ (neg_nonpos.mpr (by positivity)),
      mul_neg,mul_div_cancel₀ _ (by positivity)] at k
    refine le_of_mul_le_mul_right ?_ hB
    simp only [gain,zero_div,add_zero,one_mul]
    linarith only [k]
  apply le_of_not_gt
  intro hn
  have pos : 0 < δ+s-L*δ := by
    refine sub_pos.mpr ?_
    have k := mul_lt_mul_of_pos_right hn hd
    unfold gain at k
    rw [add_mul,one_mul,div_mul_cancel₀ _ hd.ne'] at k
    exact k
  let e := min (B/(2*δ)) (min s (δ+s-L*δ))
  have ep : 0 < e := lt_min (by positivity) (lt_min he pos)
  have es : e ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have ec : e ≤ δ+s-L*δ := (min_le_right _ _).trans (min_le_right _ _)
  have k : e ≤ B/(2*δ) := min_le_left _ _
  have g := h (2*δ*e) ⟨by positivity,by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp k⟩
  rw [mul_div_cancel_left₀ _ (show 2*δ ≠ 0 by positivity),
    lift_nonneg δ hs,lift_nonneg δ (sub_nonneg.mpr es)] at g
  linarith only [g,mul_le_mul_of_nonneg_right ec ep.le,sq_pos_of_pos ep]

theorem optimal (hd : 0 < δ) (hu : δ ≤ 1/4)
    (ht : 0 ≤ T) (c : Clock T a v) (L : ℝ) :
    (∀ m > 0, ∀ x ∈ reach δ T v m, |x - lift δ (a T)| ≤ L*m) ↔ gain δ (a T) ≤ L := by
  have ha := (c.box T (right_mem_Icc.mpr ht)).1
  constructor
  · intro h
    apply sharp_gain hd ha (show (0:ℝ) < 1 by norm_num)
    intro m hm
    exact (abs_sub_le_iff.mp (h m hm.1 _ (least hd hu ht c hm.1.le).1)).2
  intro h m hm x hx
  exact (linear hd ha hm.le (contained hd hu ht c m hx)).trans
    (mul_le_mul_of_nonneg_right h hm.le)

theorem singular {s : ℝ} (hs : 0 < s) (L : ℝ) :
    ∃ δ ∈ Ioc (0:ℝ) (1/4), L < gain δ s := by
  let δ := min (1/4) (s/(|L|+1))
  have d : 0 < δ := by unfold δ; positivity
  have g : δ*(|L|+1) ≤ s :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨δ,⟨d,min_le_left _ _⟩,?_⟩
  have h : |L|+1 ≤ s/δ := (le_div_iff₀ d).mpr (by rwa [mul_comm])
  unfold gain
  linarith only [h,le_abs_self L]

end Optimal

section Measure

variable {δ T : ℝ} {a v y r M f : ℝ → ℝ}

def spent (y r : ℝ → ℝ) (t : ℝ) := |y 0| + ∫ s in (0:ℝ)..t, |r s|

theorem spent_budget (T : ℝ) (y : ℝ → ℝ) (hr : Continuous r) :
    Budget T y r (spent y r) (fun s => |r s|) := by
  refine ⟨by simp [spent],fun t _ => ?_,fun _ _ => le_rfl⟩
  exact (intervalIntegral.integral_hasDerivAt_right
    (hr.abs.intervalIntegrable 0 t) (hr.abs.stronglyMeasurableAtFilter _ _)
    hr.abs.continuousAt).const_add _

theorem spent_le {η ε : ℝ} (ht : 0 ≤ T) (hy : |y 0| ≤ η)
    (hr : Continuous r) (he : ∀ t ∈ Icc 0 T, |r t| ≤ ε) :
    spent y r T ≤ η + T*ε := by
  have k := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht
    (hr.abs.intervalIntegrable 0 T)
    (continuous_const.intervalIntegrable 0 T) he
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at k
  exact add_le_add hy k

theorem integrated (hd : 0 < δ) (hu : δ ≤ 1/4)
    (ht : 0 ≤ T) (c : Clock T a v) (h : Trace δ T v y r) (hr : Continuous r) :
    y T ∈ span δ (a T) (spent y r T) ∧
    |y T - lift δ (a T)| ≤ gain δ (a T) * spent y r T := by
  have budget := spent_budget T y hr
  have mem := bracket hd hu ht c h budget
  have t := right_mem_Icc.mpr ht
  exact ⟨mem,linear hd (c.box T t).1 (budget.nonneg t) mem⟩

end Measure

section Material

variable {b U Q δ ε η : ℝ} {w : Scalar} {x : X}

def arc (b U : ℝ) (x : X) (t : ℝ) :=
  x + (t - x 0) • Trigger.tangent b U x

def input (b U Q δ : ℝ) (w : Scalar) (x : X) :=
  Trigger.law b U Q δ x (1+b^2*x 0 + w x) (1+b^2*x 0 + (1-w x))

def defect (b U Q δ : ℝ) (w : Scalar) :=
  Carrier.rate b U w - input b U Q δ w

def cost (b U Q δ : ℝ) (w : Scalar) (x : X) :=
  spent (w ∘ arc b U x) (defect b U Q δ w ∘ arc b U x) (x 0)

theorem arc_here (b U : ℝ) (x : X) : arc b U x (x 0) = x := by simp [arc]

theorem arc_time (b U : ℝ) (x : X) (t : ℝ) : arc b U x t 0 = t := by
  simp +decide [arc,Trigger.tangent,basis,Pi.single_apply]

theorem arc_deriv (b U : ℝ) (x : X) (t : ℝ) :
    HasDerivAt (arc b U x) (Trigger.tangent b U x) t := by
  simpa only [one_smul] using ((((hasDerivAt_id' t).sub_const (x 0)).smul_const
    (Trigger.tangent b U x)).const_add x)

theorem arc_cont (b U : ℝ) (x : X) : Continuous (arc b U x) :=
  continuous_iff_continuousAt.mpr (fun t => (arc_deriv b U x t).continuousAt)

theorem arc_value (b U : ℝ) (hw : ContDiff ℝ 1 w) (x : X) (t : ℝ) :
    HasDerivAt (w ∘ arc b U x) (Carrier.rate b U w (arc b U x t)) t := by
  have ht : arc b U x t 2 = x 2 := by
    simp +decide [arc,Trigger.tangent,basis,Pi.single_apply]
  refine ((hw.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt t
    (arc_deriv b U x t)).congr_deriv ?_
  simp only [Trigger.tangent,Carrier.rate,dx,map_add,map_smul,smul_eq_mul,ht]

theorem arc_clock (b U Q T : ℝ) (x : X) :
    Clock T (Trigger.amp b U Q ∘ arc b U x) (Trigger.speed b U Q ∘ arc b U x) where
  zero := Trigger.amp_trace b U Q (.inl (arc_time _ _ _ _))
  box _ _ := Trigger.amp_bounds _ _ _ _
  speed _ hs := Trigger.speed_nonneg b U Q (by rw [arc_time]; exact hs.1)
  da t _ := (arc_value b U (Trigger.amp_c1 b U Q) x t).congr_deriv (Trigger.amp_rate b U Q _)

theorem input_eq (b U Q δ : ℝ) (w : Scalar) (x : X) :
    input b U Q δ w x = 2*Trigger.speed b U Q x * Trigger.shape δ (w x) := by
  rw [input,Trigger.law_shape,
    show (1+b^2*x 0 + w x - (1+b^2*x 0 + (1-w x))+1)/2 = w x by ring]

theorem input_cont (b U Q δ : ℝ) (hw : Continuous w) : Continuous (input b U Q δ w) := by
  have hb : Continuous (fun x : X => 1+b^2*x 0) :=
    continuous_const.add (continuous_const.mul (continuous_apply 0))
  let e : X → X × ℝ × ℝ := fun x => (x,1+b^2*x 0 + w x,1+b^2*x 0 + (1-w x))
  have hc : Continuous e :=
    continuous_id.prodMk ((hb.add hw).prodMk (hb.add (continuous_const.sub hw)))
  have h := (Trigger.law_continuous b U Q δ).comp hc
  simp only [Function.comp_def,e] at h
  unfold input
  exact h

theorem defect_cont (b U Q δ : ℝ) (hw : ContDiff ℝ 1 w) :
    Continuous (defect b U Q δ w) :=
  (Carrier.rate_cont b U hw).sub (input_cont b U Q δ hw.continuous)

theorem arc_trace (b U Q δ T : ℝ) (hw : ContDiff ℝ 1 w) (x : X) :
    Trace δ T (Trigger.speed b U Q ∘ arc b U x) (w ∘ arc b U x)
      (defect b U Q δ w ∘ arc b U x) := by
  intro t _
  refine (arc_value b U hw x t).congr_deriv ?_
  simp only [defect,Function.comp_apply,Pi.sub_apply,input_eq]
  ring

theorem lift_amp (b U Q δ : ℝ) (x : X) :
    lift δ (Trigger.amp b U Q x) = Trigger.path b U Q δ x := by
  rw [lift_nonneg δ (Trigger.amp_bounds _ _ _ _).1,Trigger.path,add_comm]

theorem trajectory (b U Q : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/4) (hw : ContDiff ℝ 1 w)
    (hx : 0 ≤ x 0) :
    w x ∈ span δ (Trigger.amp b U Q x) (cost b U Q δ w x) ∧
    |w x - Trigger.path b U Q δ x| ≤ gain δ (Trigger.amp b U Q x) * cost b U Q δ w x := by
  have h := integrated hd hu hx (arc_clock b U Q _ x) (arc_trace b U Q δ _ hw x)
    ((defect_cont b U Q δ hw).comp (arc_cont b U x))
  simpa only [Function.comp_apply,arc_here,lift_amp,cost] using h

end Material

section Rows

open MeasureTheory
variable {b U Q δ ε η : ℝ} {w : Scalar} {x : X}
variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I] [DecidableEq I]
  {p : Flow C E I} {l h : I}

/-- Row bounds only inside W, not on extensions of the bulk fields
away from their cells. -/
def RowsOn (p : Flow C E I) (W : Set X) (ε : ℝ) :=
  ∀ c, ∀ᵐ x ∂volume.restrict (p.geo.cell c), x ∈ W →
    ∀ i j, |(p.atPoint c x i).residuals j| ≤ ε

theorem tube_rows (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hw : ContDiff ℝ 1 w) (r : Scalar) (hr : Continuous r)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) :
    RowsOn (Carrier.shift p l h w r) (Trigger.tube b U Q) ε ↔
      ∀ x ∈ Trigger.tube b U Q, |Carrier.rate b U w x - r x| ≤ ε := by
  constructor
  · intro he
    have a : ∀ᵐ x ∂volume, ∀ c, x ∈ p.geo.cell c → x ∈ Trigger.tube b U Q →
        |Carrier.rate b U w x - r x| ≤ ε := by
      refine ae_all_iff.mpr (fun c => ae_imp_of_ae_restrict ?_)
      have r0 : ∀ᵐ x ∂volume.restrict (p.geo.cell c), x ∈ Trigger.tube b U Q →
          ∀ i j, |((Carrier.shift p l h w r).atPoint c x i).residuals j| ≤ ε := he c
      filter_upwards [hp.interior c,r0] with x hi hx
      exact fun ht => (Carrier.row_bound d hw r hi).mp (hx ht)
    apply (Trigger.tube_ae b U Q ((Carrier.rate_cont b U hw).sub hr).abs ε).mp
    rw [ae_restrict_iff' (Trigger.tube_closed b U Q).measurableSet]
    filter_upwards [a,ae_imp_of_ae_restrict hp.cover] with x ha hc
    intro hx
    obtain ⟨c,hm,-⟩ := hc (hz hx)
    exact ha c hm hx
  intro he c
  change ∀ᵐ x ∂volume.restrict (p.geo.cell c), x ∈ Trigger.tube b U Q →
    ∀ i j, |((Carrier.shift p l h w r).atPoint c x i).residuals j| ≤ ε
  filter_upwards [hp.interior c] with x hi
  exact fun hx => (Carrier.row_bound d hw r hi).mpr (he x hx)

theorem cost_bound (b U Q δ : ℝ) (hw : ContDiff ℝ 1 w) (hx : 0 ≤ x 0)
    (hy : |w (arc b U x 0)| ≤ η)
    (he : ∀ t ∈ Icc 0 (x 0), |defect b U Q δ w (arc b U x t)| ≤ ε) :
    cost b U Q δ w x ≤ η + x 0*ε :=
  spent_le (y := w ∘ arc b U x) hx hy
    ((defect_cont b U Q δ hw).comp (arc_cont b U x)) he

theorem gain_nonneg (hd : 0 < δ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ gain δ s :=
  add_nonneg zero_le_one (div_nonneg hs hd.le)

theorem certify (b U Q : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/4)
    (hw : ContDiff ℝ 1 w) (hx : 0 ≤ x 0)
    (hy : |w (arc b U x 0)| ≤ η)
    (he : ∀ t ∈ Icc 0 (x 0), |defect b U Q δ w (arc b U x t)| ≤ ε) :
    w x ∈ span δ (Trigger.amp b U Q x) (η + x 0*ε) ∧
    |w x - Trigger.path b U Q δ x| ≤ gain δ (Trigger.amp b U Q x) * (η + x 0*ε) := by
  obtain ⟨s,t⟩ := trajectory b U Q hd hu hw hx
  have h := cost_bound b U Q δ hw hx hy he
  exact ⟨span_mono hd h s,t.trans
    (mul_le_mul_of_nonneg_left h (gain_nonneg hd (Trigger.amp_bounds _ _ _ _).1))⟩

theorem all_rows (d : Carrier.Pair p l h b U) (hp : Solution p) (hz : p.geo.zone = univ)
    (hd : 0 < δ) (hu : δ ≤ 1/4) (hw : ContDiff ℝ 1 w)
    (he : Carrier.Within (Carrier.shift p l h w (input b U Q δ w)) ε)
    (hy : ∀ y : X, y 0 = 0 → |w y| ≤ η) (hx : 0 ≤ x 0) :
    w x ∈ span δ (Trigger.amp b U Q x) (η + x 0*ε) ∧
    |w x - Trigger.path b U Q δ x| ≤ gain δ (Trigger.amp b U Q x) * (η + x 0*ε) :=
  certify b U Q hd hu hw hx (hy _ (arc_time _ _ _ _))
    (fun _ _ => (Carrier.within_univ_iff d hp hw (input_cont _ _ _ _ hw.continuous) hz).mp he _)

theorem arc_tube (hx : x ∈ Trigger.tube b U Q) {t : ℝ} (hs : t ∈ Icc 0 (x 0)) :
    arc b U x t ∈ Trigger.tube b U Q := by
  refine ⟨?_,fun i => ?_⟩
  · rw [arc_time]
    exact ⟨hs.1,hs.2.trans hx.1.2⟩
  rw [arc,Trigger.label_along]
  exact hx.2 i

theorem local_rows (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hd : 0 < δ) (hu : δ ≤ 1/4) (hw : ContDiff ℝ 1 w)
    (he : RowsOn (Carrier.shift p l h w (input b U Q δ w)) (Trigger.tube b U Q) ε)
    (hy : ∀ y ∈ Trigger.tube b U Q, y 0 = 0 → |w y| ≤ η)
    (hx : x ∈ Trigger.tube b U Q) :
    w x ∈ span δ (Trigger.amp b U Q x) (η + x 0*ε) ∧
    |w x - Trigger.path b U Q δ x| ≤ gain δ (1/8) * (η + ε) := by
  have hr := (tube_rows d hp hw _ (input_cont _ _ _ _ hw.continuous) hz).mp he
  have h0 := hy _ (arc_tube hx (left_mem_Icc.mpr hx.1.1)) (arc_time _ _ _ _)
  have k := certify b U Q hd hu hw hx.1.1 h0 (fun _ hs => hr _ (arc_tube hx hs))
  have hε := (abs_nonneg _).trans (hr x hx)
  have hη := (abs_nonneg _).trans h0
  exact ⟨k.1,k.2.trans (mul_le_mul (gain_mono hd (Trigger.amp_tube b U Q hx))
    (add_le_add le_rfl (mul_le_of_le_one_left hε hx.1.2))
    (add_nonneg hη (mul_nonneg hx.1.1 hε)) (gain_nonneg hd (by norm_num)))⟩

end Rows

section Needle

variable {b U Q δ ε η : ℝ} {w : Scalar} {x : X}
variable {m : ℝ}

/-- A smooth material perturbation, zero on every material wall. -/
def offset (b U Q δ m : ℝ) (x : X) :=
  lift δ (Trigger.amp b U Q x - m*(4*Trigger.beta b U Q x)/(2*δ))

theorem offset_c1 (b U Q δ m : ℝ) : ContDiff ℝ 1 (offset b U Q δ m) :=
  (lift_c1 δ).comp ((Trigger.amp_c1 b U Q).sub
    ((contDiff_const.mul (contDiff_const.mul (Trigger.beta_c1 b U Q))).div_const _))

theorem offset_wall (δ m : ℝ) (hx : Trigger.wall b U Q x) : offset b U Q δ m x = 0 := by
  simp [offset,Trigger.amp_trace b U Q (.inr hx),Trigger.beta_wall b U Q hx,lift_zero]

theorem offset_size (b U Q : ℝ) (hd : 0 < δ) (hm : 0 ≤ m) (x : X) :
    -m ≤ offset b U Q δ m x ∧ offset b U Q δ m x ≤ Trigger.path b U Q δ x := by
  obtain ⟨h,k⟩ := Trigger.beta_bounds b U Q x
  have hp := (Trigger.amp_bounds b U Q x).1
  rw [offset,← lift_amp]
  constructor
  · have hm' := mul_le_of_le_one_right hm (show 4*Trigger.beta b U Q x ≤ 1 by linarith)
    have e := div_le_div_of_nonneg_right hm' (show 0 ≤ 2*δ by positivity)
    nth_rw 1 [← lift_phase hd (-m),phase_nonpos hd (neg_nonpos.mpr hm),neg_div]
    exact (lift_strict hd).monotone (by linarith only [e,hp])
  exact (lift_strict hd).monotone (sub_le_self _ (by positivity))

theorem offset_initial (b U Q : ℝ) (hd : 0 < δ) (hm : 0 ≤ m)
    (hx : x 0 = 0) : |offset b U Q δ m x| ≤ m := by
  have e := offset_size b U Q hd hm x
  rw [Trigger.path_trace _ _ _ _ (.inl hx)] at e
  exact abs_le.mpr ⟨e.1,e.2.trans hm⟩

theorem offset_peak (b U Q δ m : ℝ) :
    offset b U Q δ m (Trigger.terminal U Q) = lift δ (1/8 - m/(2*δ)) := by
  rw [offset,Trigger.amp_center b U Q rfl rfl rfl rfl,Trigger.beta_center b U Q rfl rfl rfl rfl]
  norm_num

theorem offset_rate (b U Q : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/4) (hm : 0 ≤ m) (x : X) :
    Carrier.rate b U (offset b U Q δ m) x = input b U Q δ (offset b U Q δ m) x := by
  have hs := active_slope hd
    (((offset_size b U Q hd hm x).2.trans (Trigger.path_le b U Q hu x)).trans (by norm_num))
  have h := arc_value b U (offset_c1 b U Q δ m) x (x 0)
  have d := ((arc_value b U (Trigger.amp_c1 b U Q) x (x 0)).sub_const
    (m*(4*Trigger.beta b U Q x)/(2*δ)))
  have g := (lift_rate δ _).comp (x 0) d
  rw [arc_here] at h g
  rw [show Carrier.rate b U (Trigger.amp b U Q) x = Trigger.speed b U Q x from
    Trigger.amp_rate b U Q x] at g
  have e : offset b U Q δ m ∘ arc b U x =
      lift δ ∘ (fun t => (Trigger.amp b U Q ∘ arc b U x) t - m*(4*Trigger.beta b U Q x)/(2*δ)) := by
    funext t
    simp only [offset,Function.comp_apply,arc,Trigger.beta_along]
  rw [e] at h
  rw [h.unique g,input_eq]
  simp only [Function.comp_apply,arc_here,offset] at hs ⊢
  rw [← hs]
  ring

end Needle

section Model

open MeasureTheory
variable {b U Q δ ε η : ℝ} {w : Scalar} {x : X}
variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I] [DecidableEq I]
  {p : Flow C E I} {l h : I}

theorem offset_solution (d : Carrier.Pair p l h b U) (hp : Solution p)
    (Q : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/4) (hm : 0 ≤ η) :
    let y := offset b U Q δ η
    Solution (Carrier.shift p l h y (input b U Q δ y)) := by
  apply (Carrier.solution_iff d hp (offset_c1 _ _ _ _ _) _).mpr
  exact fun _ => Filter.Eventually.of_forall (offset_rate b U Q hd hu hm)

omit [Fintype C] [Fintype I] in
theorem offset_positive (d : Carrier.Pair p l h b U)
    (Q : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/4) (hm : η ∈ Ioc (0:ℝ) (1/2))
    (c : C) (hx : 0 ≤ x 0) :
    let y := offset b U Q δ η
    let q := Carrier.shift p l h y (input b U Q δ y)
    0 < (q.field c l).e x ∧ (q.field c l).e x < (q.field c h).e x := by
  dsimp only
  rw [(Carrier.cold d _ _ c x).1,(Carrier.hot d _ _ c x).1]
  have k := offset_size b U Q hd hm.1.le x
  constructor
  · linarith only [k.1,hm.2,mul_nonneg (sq_nonneg b) hx]
  linarith only [k.2,Trigger.path_le b U Q hu x]

/-- Even exact solutions preserving the material wall and the positivity
and ordering of the two transported energies force this gain. -/
theorem necessary (d : Carrier.Pair p l h b U) (hp : Solution p)
    (Q : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/4) {L : ℝ}
    (hL : ∀ η ∈ Ioc (0:ℝ) (1/2), ∀ w : Scalar,
      let q := Carrier.shift p l h w (input b U Q δ w)
      ContDiff ℝ 1 w → Solution q →
      (∀ z, Trigger.wall b U Q z → w z = 0) →
      (∀ c, ∀ z : X, 0 ≤ z 0 → 0 < (q.field c l).e z ∧ (q.field c l).e z < (q.field c h).e z) →
      (∀ z : X, z 0 = 0 → |w z| ≤ η) →
      ∀ᵐ z ∂volume.restrict (Trigger.tube b U Q), |w z - Trigger.path b U Q δ z| ≤ L*η) :
    gain δ (1/8) ≤ L := by
  apply sharp_gain hd (by norm_num) (show (0:ℝ) < 1/2 by norm_num)
  intro m hm
  have h := hL m hm (offset b U Q δ m) (offset_c1 b U Q δ m)
    (offset_solution d hp Q hd hu hm.1.le)
    (fun _ hz => offset_wall δ m hz)
    (fun c _ hx => offset_positive d Q hd hu hm c hx)
    (fun _ hz => offset_initial b U Q hd hm.1.le hz)
  have hc := ((offset_c1 b U Q δ m).continuous.sub (Trigger.path_c1 b U Q δ).continuous).abs
  have k := (Trigger.tube_ae b U Q hc (L*m)).mp h _ (Trigger.terminal_mem b U Q)
  rw [offset_peak,← lift_amp,Trigger.amp_center b U Q rfl rfl rfl rfl] at k
  exact (abs_sub_le_iff.mp k).2

/-- The least gain from the sum of initial and a.e. bulk-row tolerances
to the essential-supremum transfer error on the moving material tube. -/
theorem optimal_rows (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hd : 0 < δ) (hu : δ ≤ 1/4) (L : ℝ) :
    (∀ η ε, ∀ w : Scalar, ContDiff ℝ 1 w →
      RowsOn (Carrier.shift p l h w (input b U Q δ w)) (Trigger.tube b U Q) ε →
      (∀ z ∈ Trigger.tube b U Q, z 0 = 0 → |w z| ≤ η) →
      ∀ᵐ z ∂volume.restrict (Trigger.tube b U Q), |w z - Trigger.path b U Q δ z| ≤ L*(η+ε)) ↔
    gain δ (1/8) ≤ L := by
  constructor
  · intro hL
    apply necessary d hp Q hd hu
    intro m _ y _ f s _ _ i
    have he := (Carrier.solution_iff d hp f (input b U Q δ y)).mp s
    have he' := (Carrier.within_iff (ε := 0) d hp f (input b U Q δ y)).mpr
      (fun c => by filter_upwards [he c] with x hx; rw [hx,sub_self,abs_zero])
    have hr : RowsOn (Carrier.shift p l h y (input b U Q δ y)) (Trigger.tube b U Q) 0 := by
      intro c
      filter_upwards [he' c] with x hx using fun _ => hx
    simpa only [add_zero] using hL m 0 y f hr (fun z _ => i z)
  intro k m e y f r i
  filter_upwards [ae_restrict_mem (Trigger.tube_closed b U Q).measurableSet] with x hx
  have h := (local_rows d hp hz hd hu f r i hx).2
  have hε := (abs_nonneg _).trans ((tube_rows d hp f _ (input_cont _ _ _ _ f.continuous) hz).mp r x hx)
  have hη := (abs_nonneg _).trans
    (i _ (arc_tube hx (left_mem_Icc.mpr hx.1.1)) (arc_time _ _ _ _))
  exact h.trans (mul_le_mul_of_nonneg_right k (add_nonneg hη hε))

end Model

end Kasumi.TransportBound

end

#print axioms Kasumi.TransportBound.slope_pos
#print axioms Kasumi.TransportBound.slope_mono
#print axioms Kasumi.TransportBound.lift_rate
#print axioms Kasumi.TransportBound.lift_c1
#print axioms Kasumi.TransportBound.lift_strict
#print axioms Kasumi.TransportBound.lift_nonpos
#print axioms Kasumi.TransportBound.lift_nonneg
#print axioms Kasumi.TransportBound.lift_zero
#print axioms Kasumi.TransportBound.phase_nonpos
#print axioms Kasumi.TransportBound.phase_nonneg
#print axioms Kasumi.TransportBound.phase_cont
#print axioms Kasumi.TransportBound.lift_phase
#print axioms Kasumi.TransportBound.phase_lift
#print axioms Kasumi.TransportBound.phase_strict
#print axioms Kasumi.TransportBound.phase_zero
#print axioms Kasumi.TransportBound.phase_rate
#print axioms Kasumi.TransportBound.phase_deriv
#print axioms Kasumi.TransportBound.shape_slope
#print axioms Kasumi.TransportBound.barrier
#print axioms Kasumi.TransportBound.Budget.nonneg
#print axioms Kasumi.TransportBound.phase_trace
#print axioms Kasumi.TransportBound.lift_small
#print axioms Kasumi.TransportBound.lower
#print axioms Kasumi.TransportBound.upper
#print axioms Kasumi.TransportBound.bracket
#print axioms Kasumi.TransportBound.span_mono
#print axioms Kasumi.TransportBound.gain_scale
#print axioms Kasumi.TransportBound.deficit
#print axioms Kasumi.TransportBound.excess
#print axioms Kasumi.TransportBound.excess_le
#print axioms Kasumi.TransportBound.linear
#print axioms Kasumi.TransportBound.gain_mono
#print axioms Kasumi.TransportBound.contained
#print axioms Kasumi.TransportBound.clock_rise
#print axioms Kasumi.TransportBound.active_slope
#print axioms Kasumi.TransportBound.shifted
#print axioms Kasumi.TransportBound.shift_reaches
#print axioms Kasumi.TransportBound.attain
#print axioms Kasumi.TransportBound.exact_span
#print axioms Kasumi.TransportBound.least
#print axioms Kasumi.TransportBound.sharp_gain
#print axioms Kasumi.TransportBound.optimal
#print axioms Kasumi.TransportBound.singular
#print axioms Kasumi.TransportBound.spent_budget
#print axioms Kasumi.TransportBound.spent_le
#print axioms Kasumi.TransportBound.integrated
#print axioms Kasumi.TransportBound.arc_here
#print axioms Kasumi.TransportBound.arc_time
#print axioms Kasumi.TransportBound.arc_deriv
#print axioms Kasumi.TransportBound.arc_cont
#print axioms Kasumi.TransportBound.arc_value
#print axioms Kasumi.TransportBound.arc_clock
#print axioms Kasumi.TransportBound.input_eq
#print axioms Kasumi.TransportBound.input_cont
#print axioms Kasumi.TransportBound.defect_cont
#print axioms Kasumi.TransportBound.arc_trace
#print axioms Kasumi.TransportBound.lift_amp
#print axioms Kasumi.TransportBound.trajectory
#print axioms Kasumi.TransportBound.tube_rows
#print axioms Kasumi.TransportBound.cost_bound
#print axioms Kasumi.TransportBound.gain_nonneg
#print axioms Kasumi.TransportBound.certify
#print axioms Kasumi.TransportBound.all_rows
#print axioms Kasumi.TransportBound.arc_tube
#print axioms Kasumi.TransportBound.local_rows
#print axioms Kasumi.TransportBound.offset_c1
#print axioms Kasumi.TransportBound.offset_wall
#print axioms Kasumi.TransportBound.offset_size
#print axioms Kasumi.TransportBound.offset_initial
#print axioms Kasumi.TransportBound.offset_peak
#print axioms Kasumi.TransportBound.offset_rate
#print axioms Kasumi.TransportBound.offset_solution
#print axioms Kasumi.TransportBound.offset_positive
#print axioms Kasumi.TransportBound.necessary
#print axioms Kasumi.TransportBound.optimal_rows
