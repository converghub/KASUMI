import ignition

/-! Joint minimax energy and exchange bounds on the material tube. -/
noncomputable section

/-! A simultaneous energy and power estimate on the material tube.
The two radii are fractions of the full respective diameters. -/
namespace Kasumi.Ignition
open Coupled General MeasureTheory Set

variable {b U Q e p : ℝ} {z r w : Scalar}


/-- Only directional differentiability is needed at a crossing. -/
structure Track (b U Q δ : ℝ) (w : Scalar) : Prop where
  continuous : Continuous w
  along : ∀ x : X, Branch δ (fun s => Trigger.amp b U Q (line b U x s))
    (fun s => Trigger.speed b U Q (line b U x s)) (fun s => w (line b U x s))

theorem track {δ : ℝ} (h : History b U Q δ w) : Track b U Q δ w :=
  ⟨h.smooth.continuous,branch h⟩

theorem track_cont {δ : ℝ} (h : Track b U Q δ w) : Continuous (source b U Q δ w) := by
  have hb : Continuous (base b) := continuous_const.add (continuous_const.mul (continuous_apply 0))
  let u : X → X × ℝ × ℝ := fun x => (x,base b x + w x,base b x+(1-w x))
  have cf : Continuous u := continuous_id.prodMk
    ((hb.add h.continuous).prodMk (hb.add (continuous_const.sub h.continuous)))
  have t := (Trigger.law_continuous b U Q δ).comp cf
  simp only [Function.comp_def,u] at t
  unfold source
  exact t

theorem track_bound {δ : ℝ} (h : Track b U Q δ w) (hd : 0 ≤ δ)
    {x : X} (ht : 0 ≤ x 0) : 0 ≤ w x ∧ w x ≤ Trigger.path b U Q δ x := by
  simpa only [here,Trigger.path] using
    And.intro (nonnegative (h.along x) ht) (upper (h.along x) hd ht)

theorem track_power {δ : ℝ} (h : Track b U Q δ w) (hd : 0 ≤ δ) (hu : δ ≤ 1/4)
    {x : X} (ht : 0 ≤ x 0) :
    0 ≤ source b U Q δ w x ∧ source b U Q δ w x ≤ Trigger.power b U Q δ x := by
  obtain ⟨a,c⟩ := track_bound h hd ht
  have z := Trigger.speed_nonneg b U Q ht
  rw [scalar]
  refine ⟨current_nonnegative δ _ z, ?_⟩
  have e := active_source b U Q hd hu
  rw [← congrFun e x, scalar, current_eq _ _ (Trigger.path_nonneg b U Q hd x)
    (Trigger.path_le b U Q hu x)]
  exact (current_upper _ z a).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (add_le_add le_rfl c)) (mul_nonneg zero_le_two z))

theorem along_value (h : Track b U Q 0 w) (x : X) :
    ∃ θ ∈ Icc (0:ℝ) (1/4), ∀ t ≥ 0,
      w (line b U x t) = Evolve.start (Trigger.amp b U Q (line b U x t) - θ) :=
  classify (h.along x)

def Covers (b U Q : ℝ) (z r : Scalar) (e p : ℝ) :=
  ∀ w, History b U Q 0 w →
    ∀ᵐ x ∂volume.restrict (Trigger.tube b U Q),
      64*|w x-z x| ≤ e ∧ 32*|source b U Q 0 w x-r x| ≤ p

def CanFit (b U Q e p : ℝ) :=
  ∃ z, History b U Q 0 z ∧ Covers b U Q z (source b U Q 0 z) e p

theorem diameters (h : Covers b U Q z r e p) : 1/2 ≤ e ∧ 1/2 ≤ p := by
  have h₀ := h 0 (stopped b U Q)
  have h₁ := h _ (active b U Q le_rfl (by norm_num))
  simp only [at_rest b U Q (δ := 0) le_rfl,Pi.zero_apply,mul_zero,
    active_source b U Q (δ := 0) le_rfl (by norm_num)] at h₀ h₁
  have ha : ∀ᵐ x ∂volume.restrict (Trigger.tube b U Q),
      Trigger.path b U Q 0 x ≤ 2*e/64 ∧ Trigger.power b U Q 0 x ≤ 2*p/32 := by
    filter_upwards [h₀,h₁] with x hx hy
    exact ⟨by linarith only [hx.1,hy.1,le_abs_self (Trigger.path b U Q 0 x-z x), neg_le_abs (0-z x)],by linarith only [hx.2,hy.2,le_abs_self (Trigger.power b U Q 0 x-r x), neg_le_abs (0-r x)]⟩
  have m := (Trigger.path_max_ae b U Q (δ := 0) le_rfl _).mp (ha.mono fun _ y => y.1)
  have n := (Trigger.power_max_ae b U Q _).mp (ha.mono fun _ y => y.2)
  constructor <;> linarith only [m,n]

theorem box_bound (a : History b U Q 0 w) {x : X} (hx : x ∈ Trigger.tube b U Q) :
    (0 ≤ w x ∧ w x ≤ Trigger.path b U Q 0 x) ∧
    (0 ≤ source b U Q 0 w x ∧ source b U Q 0 w x ≤ Trigger.power b U Q 0 x) :=
  ⟨dominant a le_rfl hx.1.1,power_bound a le_rfl (by norm_num) hx.1.1⟩

theorem independent (b U Q e p : ℝ) :
    (∃ z r, Covers b U Q z r e p) ↔ 1/2 ≤ e ∧ 1/2 ≤ p := by
  refine ⟨fun ⟨_,_,h⟩ => diameters h,fun ⟨he,hp⟩ =>
    ⟨fun x => Trigger.path b U Q 0 x/2,fun x => Trigger.power b U Q 0 x/2,?_⟩⟩
  intro w hw
  filter_upwards [ae_restrict_mem (Trigger.tube_closed b U Q).measurableSet] with x hx
  obtain ⟨l,h⟩ := box_bound hw hx
  have hu := Trigger.path_tube b U Q (δ := 0) le_rfl hx
  have hr := Trigger.power_tube b U Q hx
  constructor
  · rw [← abs_of_pos (by norm_num : (0:ℝ) < 64),← abs_mul,abs_le]
    constructor <;> linarith only [hu,l.1,l.2,he]
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 32),← abs_mul,abs_le]
  constructor <;> linarith only [hr,h.1,h.2,hp]

theorem covers_everywhere (h : Covers b U Q z r e p)
    (hz : Continuous z) (hr : Continuous r) (a : History b U Q 0 w)
    {x : X} (hx : x ∈ Trigger.tube b U Q) :
    64*|w x-z x| ≤ e ∧ 32*|source b U Q 0 w x-r x| ≤ p := by
  have k := h w a
  exact ⟨(Trigger.tube_ae b U Q (continuous_const.mul (a.smooth.continuous.sub hz).abs) e).mp
      (k.mono fun _ y => y.1) x hx,
    (Trigger.tube_ae b U Q
      (continuous_const.mul ((source_continuous a.smooth b U Q 0).sub hr).abs) p).mp
      (k.mono fun _ y => y.2) x hx⟩

theorem root_source (h : Track b U Q 0 w) {x : X} (ht : 0 ≤ x 0) :
    source b U Q 0 w x = 2*Trigger.speed b U Q x*Real.sqrt (w x) := by
  obtain ⟨hn,hu⟩ := track_bound h le_rfl ht
  rw [scalar,current_eq _ _ hn (hu.trans (Trigger.path_le b U Q (by norm_num) _))]
  simp

end Kasumi.Ignition

namespace Kasumi.Ignition
open General Coupled Set MeasureTheory

def factor := 3 * Real.sqrt 3 / 4

theorem factor_range : 1 < factor ∧ factor < 4/3 := by
  have a : 4/3 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have b : Real.sqrt 3 < 16/9 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  unfold factor
  constructor <;> linarith

def Frontier (e p : ℝ) :=
  ∃ k ∈ Icc (1/2:ℝ) 1, k^2 ≤ e ∧ 1-k^2 ≤ e ∧ k ≤ p ∧ factor*(1-k) ≤ p

variable {b U Q e p : ℝ} {w : Scalar}

theorem endpoint (b U Q : ℝ) :
    line b U (Trigger.terminal U Q) (Real.sqrt 3/3) = Trigger.peak U Q := by
  funext i
  fin_cases i <;> simp +decide [line,Trigger.terminal,Trigger.peak,Trigger.tangent,basis,Pi.single_apply]
  all_goals ring

theorem peak_clock (b U Q : ℝ) : Trigger.amp b U Q (Trigger.peak U Q) = 1/16 := by
  have e : Trigger.beta b U Q (Trigger.peak U Q) = 1/4 := by
    simp [Trigger.beta,Trigger.peak_label,Trigger.gate]
  rw [Trigger.amp,e,show Trigger.peak U Q 0 = Real.sqrt 3/3 by rfl,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem two_samples (hw : Track b U Q 0 w) :
    ∃ k ∈ Icc (0:ℝ) 1,
      64*w (Trigger.terminal U Q) = k^2 ∧
      32*source b U Q 0 w (Trigger.terminal U Q) = k ∧
      32*(Trigger.power b U Q 0 (Trigger.peak U Q)-source b U Q 0 w (Trigger.peak U Q)) =
        factor*(1-max (1/2) k) := by
  obtain ⟨θ,hθ,h⟩ := along_value hw (Trigger.terminal U Q)
  let k := 8*max (1/8-θ) 0
  have ha := h 1 zero_le_one
  have h₁ : line b U (Trigger.terminal U Q) 1 = Trigger.terminal U Q := here _ _ _
  have ht : Trigger.terminal U Q 0 = 1 := rfl
  rw [h₁,Trigger.amp_center _ _ _ ht rfl rfl rfl,Evolve.start] at ha
  have hb := h (Real.sqrt 3/3) (by positivity)
  rw [endpoint,peak_clock,Evolve.start] at hb
  have hn : 0 ≤ k := by unfold k; positivity
  have hu : k ≤ 1 := by
    unfold k
    have hi : max (1/8-θ) 0 ≤ 1/8 := max_le (by linarith [hθ.1]) (by norm_num)
    linarith
  refine ⟨k,⟨hn,hu⟩,?_,?_,?_⟩
  · rw [ha]
    unfold k
    ring
  · rw [root_source hw (by rw [ht];norm_num),ha,Real.sqrt_sq (le_max_right _ _),
      Trigger.speed_center b U Q ht rfl rfl rfl]
    unfold k
    ring
  rw [root_source hw (Trigger.peak_mem b U Q).1.1,hb,Real.sqrt_sq (le_max_right _ _),
    Trigger.power,peak_clock,Trigger.peak_speed]
  have e : max (1/2) k = 1/2 + 8*max (1/16-θ) 0 := by
    unfold k
    rcases le_total θ (1/16) with h|h
    · rw [max_eq_left (by linarith : 0 ≤ 1/8-θ),max_eq_left (by linarith : 0 ≤ 1/16-θ),
        max_eq_right (by linarith : (1:ℝ)/2 ≤ 8*(1/8-θ))]
      ring
    have he : max (1/8-θ) 0 ≤ 1/16 := max_le (by linarith) (by norm_num)
    rw [max_eq_right (by linarith : 1/16-θ ≤ 0),
      max_eq_left (by linarith : 8*max (1/8-θ) 0 ≤ 1/2)]
    ring
  rw [e]
  unfold factor
  ring

theorem required {z : Scalar} (hz : Track b U Q 0 z)
    (h : Covers b U Q z (source b U Q 0 z) e p) : Frontier e p := by
  have c {w : Scalar} := covers_everywhere (w := w) h hz.continuous (track_cont hz)
  have a := c (stopped b U Q) (Trigger.terminal_mem b U Q)
  have d := c (active b U Q le_rfl (by norm_num)) (Trigger.terminal_mem b U Q)
  have f := c (active b U Q le_rfl (by norm_num)) (Trigger.peak_mem b U Q)
  simp only [Pi.zero_apply,at_rest b U Q (δ := 0) le_rfl,mul_zero,zero_sub,abs_neg] at a
  rw [Trigger.path_center b U Q (x := Trigger.terminal U Q) _ rfl rfl rfl rfl] at d
  rw [active_source b U Q (δ := 0) le_rfl (by norm_num)] at f
  obtain ⟨k,hk,ha,hb,hc⟩ := two_samples hz
  have lo : k^2 ≤ e := by linarith only [ha,a.1,le_abs_self (z (Trigger.terminal U Q))]
  have hi : 1-k^2 ≤ e := by
    linarith only [ha,d.1,le_abs_self (1/64+0/4-z (Trigger.terminal U Q))]
  have kp : k ≤ p := by linarith only [hb,a.2,le_abs_self (source b U Q 0 z (Trigger.terminal U Q))]
  have h₀ := diameters h
  refine ⟨max (1/2) k,⟨le_max_left _ _,max_le (by norm_num) hk.2⟩,?_,?_,
    max_le h₀.2 kp,?_⟩
  · rcases le_total k (1/2) with u|u
    · rw [max_eq_left u];linarith only [h₀.1]
    rwa [max_eq_right u]
  · exact (sub_le_sub_left (pow_le_pow_left₀ hk.1 (le_max_right (1/2) k) 2) 1).trans hi
  linarith only [hc,f.2,le_abs_self
    (Trigger.power b U Q 0 (Trigger.peak U Q)-source b U Q 0 z (Trigger.peak U Q))]

theorem necessary (h : CanFit b U Q e p) : Frontier e p :=
  let ⟨_,hz,hc⟩ := h
  required (track hz) hc

end Kasumi.Ignition

namespace Kasumi.Ignition
open General Coupled Set MeasureTheory

variable {b U Q e p a v k : ℝ}

theorem trial_bounds (hk : k ∈ Icc (1/2:ℝ) 1) (ha : a ∈ Icc (0:ℝ) (1/8))
    (hv : 0 ≤ v) (hf : v ≤ 3 * Real.sqrt 3 / 32) (hp : 2*v*a ≤ 1/32) :
    let y := max (a-(1-k)/8) 0
    64*y^2 ≤ k^2 ∧ 64*(a^2-y^2) ≤ 1-k^2 ∧
    32*(2*v*y) ≤ k ∧ 32*(2*v*a-2*v*y) ≤ factor*(1-k) := by
  obtain ⟨hl,hu⟩ := hk
  obtain ⟨h₀,h₁⟩ := ha
  have kn : 0 ≤ k := by linarith
  let y := max (a-(1-k)/8) 0
  have yp : 0 ≤ y := le_max_right _ _
  have yl : a-(1-k)/8 ≤ y := le_max_left _ _
  have yt : y ≤ k*a := max_le
    (by nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h₁)])
    (mul_nonneg kn h₀)
  have yk : y ≤ k/8 := by nlinarith only [yt,mul_le_mul_of_nonneg_left h₁ kn]
  have ya : y ≤ a := yt.trans (mul_le_of_le_one_left h₀ hu)
  have eq : a^2 - y^2 ≤ (1-k)/8 * ((1+k)/8) := by
    rw [sq_sub_sq,mul_comm (a+y)]
    exact mul_le_mul (by linarith only [yl]) (by linarith only [yk,h₁])
      (add_nonneg h₀ yp) (by linarith only [hu])
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith only [pow_le_pow_left₀ yp yk 2]
  · linarith only [eq]
  · linarith only [mul_le_mul_of_nonneg_left yt hv, mul_le_mul_of_nonneg_left hp kn]
  · unfold factor
    linarith only [mul_le_mul hf (show a-y ≤ (1-k)/8 by linarith only [yl]) (sub_nonneg.mpr ya) (by positivity)]

theorem sufficient (b U Q : ℝ) (f : Frontier e p) : CanFit b U Q e p := by
  obtain ⟨k,hk,ke,ek,kp,pk⟩ := f
  let θ : Vec → ℝ := fun _ => (1-k)/8
  let z := wait b U Q θ
  have h : History b U Q 0 z := waiting b U Q contDiff_const
    (fun _ => div_nonneg (sub_nonneg.mpr hk.2) (by norm_num))
  refine ⟨z,h,fun w hw => ?_⟩
  filter_upwards [ae_restrict_mem (Trigger.tube_closed b U Q).measurableSet] with x hx
  let a := Trigger.amp b U Q x
  let v := Trigger.speed b U Q x
  let y := max (a - (1-k)/8) 0
  have hv := Trigger.speed_nonneg b U Q hx.1.1
  have hr : 2*v*a ≤ 1/32 := by simpa only [Trigger.power,zero_add] using Trigger.power_tube b U Q hx
  have hy := trial_bounds hk ⟨(Trigger.amp_bounds b U Q x).1,Trigger.amp_tube b U Q hx⟩ hv
    ((le_abs_self _).trans (Trigger.speed_sharp b U Q x)) hr
  have t : z x = y^2 := rfl
  have u : source b U Q 0 z x = 2*v*y := by rw [root_source (track h) hx.1.1,t,Real.sqrt_sq
    (show 0 ≤ y from le_max_right _ _)]
  obtain ⟨⟨w₀,w₁⟩,⟨r₀,r₁⟩⟩ := box_bound hw hx
  simp only [Trigger.path,Trigger.power,mul_zero,zero_mul,add_zero,zero_add] at w₁ r₁
  rw [t,u]
  have dy : 64*y^2 ≤ e := hy.1.trans ke
  have uy : 64*(a^2-y^2) ≤ e := hy.2.1.trans ek
  have dp : 32*(2*v*y) ≤ p := hy.2.2.1.trans kp
  have up : 32*(2*v*a-2*v*y) ≤ p := hy.2.2.2.trans pk
  change w x ≤ a^2 at w₁
  change source b U Q 0 w x ≤ 2*v*a at r₁
  constructor
  · rw [← abs_of_pos (by norm_num : (0:ℝ) < 64),← abs_mul,abs_le]
    constructor <;> linarith only [w₀,w₁,dy,uy]
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 32),← abs_mul,abs_le]
  constructor <;> linarith only [r₀,r₁,dp,up]

theorem pareto (b U Q e p : ℝ) : CanFit b U Q e p ↔ Frontier e p :=
  ⟨necessary,sufficient b U Q⟩

end Kasumi.Ignition

namespace Kasumi.Ignition
open Coupled General Set

def joint := (Real.sqrt 5-1)/2
def fastest := factor/(1+factor)

theorem joint_interval : 3/5 < joint ∧ joint < 2/3 ∧ joint^2+joint = 1 := by
  have a : 11/5 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have b : Real.sqrt 5 < 7/3 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  unfold joint
  exact ⟨by linarith, by linarith, by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]⟩

theorem fastest_interval : 1/2 < fastest ∧ fastest < 3/5 ∧ factor*(1-fastest) = fastest := by
  obtain ⟨l,u⟩ := factor_range
  have h : 0 < 1+factor := by linarith
  unfold fastest
  exact ⟨(lt_div_iff₀ h).mpr (by linarith), (div_lt_iff₀ h).mpr (by linarith),
    by field_simp⟩

theorem joint_optimal (b U Q r : ℝ) : CanFit b U Q r r ↔ joint ≤ r := by
  obtain ⟨a,d,t⟩ := joint_interval
  rw [pareto]
  constructor
  · rintro ⟨k,hk,-,he,hp,-⟩
    by_contra! hn
    have hq := pow_le_pow_left₀ (show 0 ≤ k by linarith [hk.1]) (hp.trans hn.le) 2
    linarith only [hq,he,t,hn]
  intro hr
  have hf := factor_range.2
  refine ⟨joint, ⟨by linarith,by linarith⟩,by linarith,by linarith,hr,?_⟩
  linarith only [hr,a,mul_le_mul_of_nonneg_right hf.le (by linarith : 0 ≤ 1-joint)]

theorem power_optimal (b U Q p : ℝ) : (∃ e, CanFit b U Q e p) ↔ fastest ≤ p := by
  obtain ⟨l,u,h⟩ := fastest_interval
  have f := factor_range.1
  constructor
  · rintro ⟨e,t⟩
    obtain ⟨k,-,-,-,hp,hf⟩ := necessary t
    by_contra! hn
    have hs := mul_le_mul_of_nonneg_left (sub_le_sub_left (hp.trans hn.le) 1)
      (by linarith : 0 ≤ factor)
    linarith only [hs,h,hf,hn]
  intro hp
  exact ⟨1,sufficient b U Q ⟨fastest,⟨l.le,by linarith⟩,by nlinarith,by nlinarith,hp,h.trans_le hp⟩⟩

theorem energy_optimal (b U Q e : ℝ) : (∃ p, CanFit b U Q e p) ↔ 1/2 ≤ e := by
  constructor
  · rintro ⟨_,z,_,h⟩
    exact (diameters h).1
  intro he
  let k := Real.sqrt (1/2)
  have l : 1/2 ≤ k := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have u : k ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by norm_num⟩
  have s : k^2 = 1/2 := Real.sq_sqrt (by norm_num)
  exact ⟨max k (factor*(1-k)),sufficient b U Q
    ⟨k,⟨l,u⟩,s.trans_le he,by linarith,le_max_left _ _,le_max_right _ _⟩⟩

/-- The feasible boundary is parametrized without reference to the solve.
The set is weakly upward closed, so the endpoints are included. -/
theorem error_tradeoff (b U Q e p : ℝ) :
    CanFit b U Q e p ↔ 1/2 ≤ e ∧ fastest ≤ p ∧ 1 ≤ e+p^2 := by
  obtain ⟨l,u,f⟩ := fastest_interval
  have c := factor_range.1
  constructor
  · intro h
    obtain ⟨k,hk,-,he,hp,-⟩ := necessary h
    exact ⟨(energy_optimal b U Q e).mp ⟨p,h⟩,(power_optimal b U Q p).mp ⟨e,h⟩,
      by linarith only [he,pow_le_pow_left₀ (show 0 ≤ k by linarith [hk.1]) hp 2]⟩
  rintro ⟨he,hp,h⟩
  let m := Real.sqrt (1/2)
  have ml : 3/5 ≤ m := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have mu : m ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by norm_num⟩
  have ms : m^2 = 1/2 := Real.sq_sqrt (by norm_num)
  let k := min p m
  have hk : fastest ≤ k := le_min hp (u.le.trans ml)
  have km : k ≤ m := min_le_right _ _
  refine sufficient b U Q ⟨k,⟨l.le.trans hk,km.trans mu⟩,?_,?_,min_le_left _ _,?_⟩
  · exact (pow_le_pow_left₀ (by linarith : 0 ≤ k) km 2).trans (ms.trans_le he)
  · unfold k
    rcases le_total p m with e|e
    · rw [min_eq_left e]; linarith
    rw [min_eq_right e]; linarith
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hk 1)
    (by linarith : 0 ≤ factor)).trans (f.trans_le hp)

end Kasumi.Ignition

namespace Kasumi.Ignition
open General Coupled MeasureTheory Set

variable {C E I : Type*} [MeasurableSpace E] [DecidableEq I]
  {g : Flow C E I} {l h : I} {b U Q δ e p : ℝ} {w v : Scalar}

def Close (a z : Flow C E I) (c : C) (x : X) (e p : ℝ) :=
  ∀ i, 64 * |(a.field c i).e x - (z.field c i).e x| ≤ e ∧
    32 * |a.input c x i - z.input c x i| ≤ p

theorem close_iff (d : Carrier.Pair g l h b U) (w v : Scalar) (c : C)
    (x : X) (Q δ e p : ℝ) :
    Close (trial g l h b U Q δ w) (trial g l h b U Q δ v) c x e p ↔
    64*|w x - v x| ≤ e ∧ 32*|source b U Q δ w x-source b U Q δ v x| ≤ p := by
  unfold Close trial
  constructor
  · intro t
    simpa only [(Carrier.cold d _ _ c x).1,(Carrier.cold d _ _ c x).2.1,add_sub_add_left_eq_sub]
      using t l
  intro a i
  by_cases hi : i=l
  · simpa only [hi,(Carrier.cold d _ _ c x).1,(Carrier.cold d _ _ c x).2.1,
      add_sub_add_left_eq_sub] using a
  by_cases hj : i=h
  · rw [hj,(Carrier.hot d _ _ c x).1,(Carrier.hot d _ _ c x).1,
      (Carrier.hot d _ _ c x).2.1,(Carrier.hot d _ _ c x).2.1,add_sub_add_left_eq_sub,
      sub_sub_sub_cancel_left,sub_sub_sub_cancel_left,abs_sub_comm,abs_sub_comm (source b U Q δ v x)]
    exact a
  rw [(Carrier.unchanged _ _ _ c hi hj).1,(Carrier.unchanged _ _ _ c hi hj).1,
    (Carrier.unchanged _ _ _ c hi hj).2.2 x,(Carrier.unchanged _ _ _ c hi hj).2.2 x,
    sub_self,sub_self,abs_zero,mul_zero,mul_zero]
  exact ⟨(by positivity : 0 ≤ 64*|w x-v x|).trans a.1,
    (by positivity : 0 ≤ 32*|source b U Q δ w x-source b U Q δ v x|).trans a.2⟩

variable [Fintype C] [Fintype I] [Nonempty C]

def PhysicalCenter (g : Flow C E I) (l h : I) (b U Q e p : ℝ) :=
  ∃ z, Fitted g l h b U Q 0 z ∧ ∀ w, Fitted g l h b U Q 0 w →
    ∀ᵐ x ∂volume.restrict (Trigger.tube b U Q), ∀ c, x ∈ g.geo.cell c →
      Close (trial g l h b U Q 0 w) (trial g l h b U Q 0 z) c x e p

theorem center_equiv (d : Carrier.Pair g l h b U) (a : Solution g) (hg : g.geo.zone = univ)
    (Q e p : ℝ) : PhysicalCenter g l h b U Q e p ↔ CanFit b U Q e p := by
  constructor
  · rintro ⟨z,hz,k⟩
    refine ⟨z,(fitted_iff d a hg).mp hz,fun w hw => ?_⟩
    have f := a.cover
    rw [hg,Measure.restrict_univ] at f
    filter_upwards [k w (fit d a hw),ae_restrict_of_ae (s := Trigger.tube b U Q) f] with x hx hcov
    obtain ⟨c,hc⟩ := hcov.exists
    exact (close_iff d _ _ _ _ _ _ _ _).mp (hx c hc)
  rintro ⟨z,hz,k⟩
  refine ⟨z,fit d a hz,fun w hw => ?_⟩
  filter_upwards [k w ((fitted_iff d a hg).mp hw)] with x hx c _
  exact (close_iff d _ _ _ _ _ _ _ _).mpr hx

theorem center_region (d : Carrier.Pair g l h b U) (a : Solution g) (hg : g.geo.zone = univ)
    (Q e p : ℝ) :
    PhysicalCenter g l h b U Q e p ↔ 1/2 ≤ e ∧ fastest ≤ p ∧ 1 ≤ e+p^2 :=
  (center_equiv d a hg Q e p).trans (error_tradeoff _ _ _ _ _)

theorem one_center (d : Carrier.Pair g l h b U) (a : Solution g) (hg : g.geo.zone = univ)
    (Q r : ℝ) : PhysicalCenter g l h b U Q r r ↔ joint ≤ r :=
  (center_equiv d a hg Q r r).trans (joint_optimal _ _ _ _)

theorem possible_energies (d : Carrier.Pair g l h b U) (a : Solution g) (hg : g.geo.zone = univ)
    (Q : ℝ) (c : C) (x : X) (ht : 0 ≤ x 0) (m : ℝ) :
    (∃ w, Fitted g l h b U Q 0 w ∧
      ((trial g l h b U Q 0 w).field c l).e x = base b x + m) ↔
      m ∈ Icc 0 ((Trigger.amp b U Q x)^2) := by
  simp only [fitted_iff d a hg,trial,(Carrier.cold d _ _ c x).1,base,add_right_inj]
  exact attainable b U Q x ht

theorem unique_future (d : Carrier.Pair g l h b U) (a : Solution g) (hg : g.geo.zone = univ)
    (hd : 0 < δ) (hu : δ ≤ 1/4) (Q : ℝ) :
    Fitted g l h b U Q δ (Trigger.path b U Q δ) ∧
    ∀ w, Fitted g l h b U Q δ w → ∀ x : X, 0 ≤ x 0 →
      w x = Trigger.path b U Q δ x ∧ source b U Q δ w x = Trigger.power b U Q δ x := by
  refine ⟨fit d a (active _ _ _ hd.le hu),fun _ f _ ht => ?_⟩
  have v := determined ((fitted_iff d a hg).mp f) hd hu ht
  exact ⟨v,by rw [← active_source b U Q hd.le hu];unfold source;rw [v]⟩

end Kasumi.Ignition

end

#print axioms Kasumi.Ignition.track
#print axioms Kasumi.Ignition.track_cont
#print axioms Kasumi.Ignition.track_bound
#print axioms Kasumi.Ignition.track_power
#print axioms Kasumi.Ignition.along_value
#print axioms Kasumi.Ignition.diameters
#print axioms Kasumi.Ignition.box_bound
#print axioms Kasumi.Ignition.independent
#print axioms Kasumi.Ignition.covers_everywhere
#print axioms Kasumi.Ignition.root_source
#print axioms Kasumi.Ignition.factor_range
#print axioms Kasumi.Ignition.endpoint
#print axioms Kasumi.Ignition.peak_clock
#print axioms Kasumi.Ignition.two_samples
#print axioms Kasumi.Ignition.required
#print axioms Kasumi.Ignition.necessary
#print axioms Kasumi.Ignition.trial_bounds
#print axioms Kasumi.Ignition.sufficient
#print axioms Kasumi.Ignition.pareto
#print axioms Kasumi.Ignition.joint_interval
#print axioms Kasumi.Ignition.fastest_interval
#print axioms Kasumi.Ignition.joint_optimal
#print axioms Kasumi.Ignition.power_optimal
#print axioms Kasumi.Ignition.energy_optimal
#print axioms Kasumi.Ignition.error_tradeoff
#print axioms Kasumi.Ignition.close_iff
#print axioms Kasumi.Ignition.center_equiv
#print axioms Kasumi.Ignition.center_region
#print axioms Kasumi.Ignition.one_center
#print axioms Kasumi.Ignition.possible_energies
#print axioms Kasumi.Ignition.unique_future
