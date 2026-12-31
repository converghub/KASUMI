import seed_curve
import ignition

/-! Thermal feedback with a transported delay. A secant factorization
controls the two-temperature gain uniformly in the material parameter.
The profile is a classical solution of the resulting transport law. -/
noncomputable section

namespace Kasumi.Selection
open General Coupled

/-- The delay parameter is evaluated on a material label. The two
temperatures enter only through their difference. -/
def kernel (δ θ cold hot : ℝ) :=
  velocity δ θ (min 1 (max ((cold-hot+1)/2) 0)) * min 1 (max 0 (2*(hot-cold)))

def law (b U Q δ : ℝ) (θ : Vec → ℝ) (x : X) (cold hot : ℝ) :=
  2 * Trigger.speed b U Q x * kernel δ (θ (Trigger.label b U Q x)) cold hot

def path (b U Q δ : ℝ) (θ : Vec → ℝ) (x : X) :=
  state δ (θ (Trigger.label b U Q x)) (Trigger.amp b U Q x)

def source (b U Q δ : ℝ) (θ : Vec → ℝ) (w : Scalar) (x : X) :=
  law b U Q δ θ x (Ignition.base b x + w x) (Ignition.base b x + (1-w x))

def shape (δ θ y : ℝ) := velocity δ θ (Trigger.active y) * Trigger.cut y

theorem kernel_shape (δ θ u v : ℝ) :
    kernel δ θ u v = shape δ θ ((u-v+1)/2) := by
  simp only [kernel,shape,Trigger.active,Trigger.cut,show 2 - 4*((u-v+1)/2) = 2*(v-u) by ring]

theorem kernel_shift (δ θ u v c : ℝ) :
    kernel δ θ (c+u) (c+v) = kernel δ θ u v := by
  rw [kernel_shape,kernel_shape,add_sub_add_left_eq_sub]

theorem kernel_state (δ θ e w : ℝ) (hw : 0 ≤ w) (hm : w ≤ 1/4) :
    kernel δ θ (e+w) (e+(1-w)) = velocity δ θ w := by
  rw [kernel_shape,show (e+w-(e+(1-w))+1)/2 = w by ring,shape,Trigger.cut_active hm,
    Trigger.active,max_eq_left hw,min_eq_right (by linarith : w ≤ 1),mul_one]

section Speed
variable {δ θ y : ℝ}

theorem velocity_pos (hd : 0 < δ) (ht : 0 ≤ θ) (hy : 0 ≤ y) :
    0 < velocity δ θ y := by
  unfold velocity
  positivity

/-- Writing the response in the root variable avoids a loss of order
when the delay stays positive and the seed decreases to zero. -/
theorem velocity_form (θ : ℝ) (hd : 0 < δ) (hy : 0 ≤ y) :
    let r := Real.sqrt (δ^2+y)
    velocity δ θ y = r^3 / (r^2 + θ*δ) := by
  dsimp only [velocity]
  rw [Real.sq_sqrt (by positivity : 0 ≤ δ^2+y)]

theorem velocity_upper (hd : 0 < δ) (ht : 0 ≤ θ) (hy : 0 ≤ y) :
    velocity δ θ y ≤ Real.sqrt (δ^2+y) := by
  rw [velocity_form θ hd hy]
  rw [div_le_iff₀ (by positivity),mul_add,← pow_succ']
  exact le_add_of_nonneg_right (by positivity)

theorem velocity_lower (hd : 0 < δ) (ht : 0 ≤ θ) (hy : 0 ≤ y) :
    Real.sqrt (δ^2+y)-velocity δ θ y ≤ Real.sqrt (θ*δ)/2 := by
  let r := Real.sqrt (δ^2+y)
  let s := Real.sqrt (θ*δ)
  have hr : 0 < r := by unfold r; positivity
  have hs : 0 ≤ s := by unfold s; positivity
  have he : s^2 = θ*δ := Real.sq_sqrt (by positivity)
  rw [velocity_form θ hd hy]
  change r - r^3/(r^2+θ*δ) ≤ s/2
  rw [← he,sub_le_comm,le_div_iff₀ (by positivity)]
  nlinarith only [mul_nonneg hs (sq_nonneg (r-s))]

theorem velocity_deviation (hd : 0 < δ) (ht : 0 ≤ θ) (hy : 0 ≤ y) :
    |velocity δ θ y - Real.sqrt y| ≤ max δ (Real.sqrt (θ*δ)/2) := by
  rw [abs_sub_le_iff]
  constructor
  · apply le_trans _ (le_max_left _ _)
    have h : Real.sqrt (δ^2+y) ≤ δ+Real.sqrt y := by
      apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
      nlinarith only [Real.sq_sqrt hy,mul_nonneg hd.le (Real.sqrt_nonneg y)]
    linarith only [h,velocity_upper hd ht hy]
  · apply le_trans _ (le_max_right _ _)
    exact (sub_le_sub_right (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg δ))) _).trans
      (velocity_lower hd ht hy)

end Speed

end Kasumi.Selection

namespace Kasumi.Selection
open General Coupled

variable {δ η : ℝ}

theorem kernel_positive (hd : 0 < δ) (hη : 0 ≤ η) (u v : ℝ) :
    0 < kernel δ η u v ↔ u < v := by
  rw [kernel]
  have p := velocity_pos hd hη (Trigger.active_nonneg ((u-v+1)/2))
  change 0 < velocity δ η (Trigger.active _) * _ ↔ _
  rw [mul_pos_iff_of_pos_left p,lt_min_iff]
  simp [lt_max_iff,sub_pos]

theorem kernel_nonneg (hd : 0 < δ) (hη : 0 ≤ η) (u v : ℝ) :
    0 ≤ kernel δ η u v := by
  rw [kernel_shape,shape]
  exact mul_nonneg (velocity_pos hd hη (Trigger.active_nonneg _)).le (Trigger.cut_bin _).1

theorem kernel_ordered (δ η : ℝ) {u v : ℝ} (h : v ≤ u) : kernel δ η u v = 0 := by
  rw [kernel,max_eq_left (show 2*(v-u) ≤ 0 by linarith),min_eq_right zero_le_one,mul_zero]

theorem kernel_deviation (hd : 0 < δ) (hη : 0 ≤ η) (u v : ℝ) :
    |kernel δ η u v - Trigger.shape 0 ((u-v+1)/2)| ≤ max δ (Real.sqrt (η*δ)/2) := by
  rw [kernel_shape,shape,Trigger.shape,Trigger.root,zero_pow (by decide : 2 ≠ 0),zero_add,
    ← sub_mul,abs_mul,abs_of_nonneg (Trigger.cut_bin _).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Trigger.cut_bin _).2).trans
    (velocity_deviation hd hη (Trigger.active_nonneg _))

variable (b U Q : ℝ) {θ : Vec → ℝ}

theorem law_trace (δ : ℝ) (θ : Vec → ℝ) {x : X} (hx : x 0 = 0 ∨ Trigger.wall b U Q x)
    (u v : ℝ) : law b U Q δ θ x u v = 0 := by
  simp only [law,Trigger.speed_trace b U Q hx,mul_zero,zero_mul]

theorem law_nonneg (hd : 0 < δ) (ht : ∀ y, 0 ≤ θ y) {x : X} (hx : 0 ≤ x 0) (u v : ℝ) :
    0 ≤ law b U Q δ θ x u v :=
  mul_nonneg (mul_nonneg (by norm_num) (Trigger.speed_nonneg b U Q hx))
    (kernel_nonneg hd (ht _) u v)

theorem law_ordered (δ : ℝ) (θ : Vec → ℝ) (x : X) {u v : ℝ} (h : v ≤ u) :
    law b U Q δ θ x u v = 0 := by rw [law,kernel_ordered _ _ h,mul_zero]

theorem entropy_production (hd : 0 < δ) (ht : ∀ y, 0 ≤ θ y) {x : X} (hx : 0 ≤ x 0)
    {u v : ℝ} (hu : 0 < u) :
    0 ≤ law b U Q δ θ x u v * (1/u-1/v) := by
  rcases le_total v u with h|h
  · rw [law_ordered b U Q δ θ x h,zero_mul]
  exact mul_nonneg (law_nonneg b U Q hd ht hx u v)
    (sub_nonneg.mpr (one_div_le_one_div_of_le hu h))

theorem law_positive (hd : 0 < δ) (ht : ∀ y, 0 ≤ θ y)
    {x : X} (hx : 0 < Trigger.speed b U Q x) (u v : ℝ) :
    0 < law b U Q δ θ x u v ↔ u < v := by
  rw [law,mul_pos_iff_of_pos_left (by positivity),kernel_positive hd (ht _)]

theorem law_continuous (hd : 0 < δ) (ht : ∀ y, 0 ≤ θ y) (hs : Continuous θ) :
    Continuous (fun z : X × ℝ × ℝ => law b U Q δ θ z.1 z.2.1 z.2.2) := by
  have u : Continuous (fun z : X × ℝ × ℝ => z.2.1) := continuous_fst.comp continuous_snd
  have v : Continuous (fun z : X × ℝ × ℝ => z.2.2) := continuous_snd.comp continuous_snd
  have t : Continuous (fun z : X × ℝ × ℝ => θ (Trigger.label b U Q z.1)) :=
    hs.comp ((Trigger.label_c1 b U Q).continuous.comp continuous_fst)
  have e : Continuous (fun z : X × ℝ × ℝ => δ^2 + min 1 (max ((z.2.1-z.2.2+1)/2) 0)) :=
    continuous_const.add (continuous_const.min
      ((((u.sub v).add continuous_const).div_const 2).max continuous_const))
  refine (continuous_const.mul ((Trigger.speed_c1 b U Q).continuous.comp continuous_fst)).mul
    (((e.sqrt.pow 3).div (e.add (t.mul continuous_const)) ?_).mul
      (continuous_const.min (continuous_const.max (continuous_const.mul (v.sub u)))))
  intro z
  have a := ht (Trigger.label b U Q z.1)
  have m := Trigger.active_nonneg ((z.2.1-z.2.2+1)/2)
  exact (show 0 < δ^2+Trigger.active ((z.2.1-z.2.2+1)/2)+θ (Trigger.label b U Q z.1)*δ
    by positivity).ne'

theorem source_continuous (hd : 0 < δ) (ht : ∀ y, 0 ≤ θ y)
    (hs : Continuous θ) {w : Scalar} (hw : Continuous w) :
    Continuous (source b U Q δ θ w) := by
  have f : Continuous (Ignition.base b) := continuous_const.add
    (continuous_const.mul (continuous_apply (0 : Slot)))
  have g : Continuous (fun x : X => (x,Ignition.base b x + w x,Ignition.base b x+(1-w x))) :=
    continuous_id.prodMk ((f.add hw).prodMk (f.add ((continuous_const (y := (1:ℝ))).sub hw)))
  simpa only [source,Function.comp_def] using (law_continuous b U Q hd ht hs).comp g

def margin (δ : ℝ) := max δ (Real.sqrt δ/4)
def lawError (δ : ℝ) := (3*Real.sqrt 3/16) * margin δ

theorem law_deviation (hd : 0 < δ) (ht : ∀ y, 0 ≤ θ y) (hv : ∀ y, θ y ≤ 1/4)
    (x : X) (u v : ℝ) :
    |law b U Q δ θ x u v - Trigger.law b U Q 0 x u v| ≤ lawError δ := by
  have cap : Real.sqrt (θ (Trigger.label b U Q x)*δ)/2 ≤ Real.sqrt δ/4 := by
    have hp := ht (Trigger.label b U Q x)
    have a : Real.sqrt (θ (Trigger.label b U Q x)*δ) ≤ Real.sqrt δ/2 := by
      apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      nlinarith only [mul_le_mul_of_nonneg_right (hv (Trigger.label b U Q x)) hd.le,
        Real.sq_sqrt hd.le]
    linarith
  rw [law,Trigger.law_shape,← mul_sub,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul (by linarith only [Trigger.speed_sharp b U Q x] :
    2*|Trigger.speed b U Q x| ≤ 3*Real.sqrt 3/16)
    ((kernel_deviation hd (ht _) u v).trans (max_le_max le_rfl cap)) (abs_nonneg _) (by positivity)

end Kasumi.Selection

namespace Kasumi.Selection
open General Coupled

def ratio (s r : ℝ) := r^3/(r^2+s)

def chord (s r u : ℝ) :=
  (u^2*r^2+s*(u^2+u*r+r^2))/((u^2+s)*(r^2+s))

variable {s r u δ η y z : ℝ}

theorem ratio_step (hs : 0 ≤ s) (hr : 0 < r) (hu : 0 < u) :
    ratio s u-ratio s r = (u-r)*chord s r u := by
  unfold ratio chord
  field_simp
  ring

theorem chord_pos (hs : 0 ≤ s) (hr : 0 < r) (hu : 0 < u) :
    0 < chord s r u := by
  unfold chord
  positivity

/-- The upper secant coefficient is sharp in the diagonal limit
u = r, s = r²/3. -/
theorem chord_bound (hs : 0 ≤ s) (hr : 0 < r) (hu : 0 < u) :
    chord s r u ≤ 9/8 := by
  unfold chord
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (u*r-3*s),mul_nonneg hs (sq_nonneg (u-r))]

theorem chord_diag (hr : 0 < r) : chord (r^2/3) r r = 9/8 := by
  unfold chord
  field_simp
  ring

theorem velocity_active (hd : 0 < δ) (η y : ℝ) :
    velocity δ η (Trigger.active y) = ratio (η*δ) (Trigger.root δ y) :=
  velocity_form η hd (Trigger.active_nonneg y)

def kernelGain (δ : ℝ) := 9/(16*δ)

theorem kernel_gain_pos (hd : 0 < δ) : 0 < kernelGain δ := by
  unfold kernelGain
  positivity

theorem velocity_step (hd : 0 < δ) (hη : 0 ≤ η) (h : y ≤ z) :
    0 ≤ velocity δ η (Trigger.active z)-velocity δ η (Trigger.active y) ∧
    velocity δ η (Trigger.active z)-velocity δ η (Trigger.active y) ≤ kernelGain δ * (z-y) := by
  have hr := Trigger.root_lower hd.le y
  have hu := Trigger.root_lower hd.le z
  have hs := mul_nonneg hη hd.le
  have hm := sub_nonneg.mpr (Trigger.root_mono δ h)
  rw [velocity_active hd,velocity_active hd,ratio_step hs (hd.trans_le hr) (hd.trans_le hu)]
  refine ⟨mul_nonneg hm (chord_pos hs (hd.trans_le hr) (hd.trans_le hu)).le,?_⟩
  refine (mul_le_mul_of_nonneg_left (chord_bound hs (hd.trans_le hr) (hd.trans_le hu)) hm).trans ?_
  rw [kernelGain,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hu hr) hm,Trigger.root_increment δ h]

theorem shape_increasing_bound (hd : 0 < δ) (hη : 0 ≤ η) (h : y ≤ z) :
    shape δ η z - shape δ η y ≤ kernelGain δ * (z-y) := by
  have h₀ := velocity_step hd hη h
  calc
    _ ≤ (velocity δ η (Trigger.active z)-velocity δ η (Trigger.active y))*Trigger.cut z := by
      rw [shape,shape,sub_mul]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Trigger.cut_step h).1
        (velocity_pos hd hη (Trigger.active_nonneg _)).le) _
    _ ≤ _ := (mul_le_of_le_one_right h₀.1 (Trigger.cut_bin _).2).trans h₀.2

theorem shape_decreasing_bound (hd : 0 < δ) (hu : δ ≤ 1/8) (hη : 0 ≤ η) (h : y ≤ z) :
    shape δ η y - shape δ η z ≤ kernelGain δ * (z-y) := by
  have h₀ := velocity_step hd hη h
  have s : 4 ≤ kernelGain δ := by
    rw [kernelGain,le_div_iff₀ (by positivity)]
    linarith
  rcases le_total (1/2) y with e|e
  · rw [shape,shape,Trigger.cut_stopped e,Trigger.cut_stopped (e.trans h),mul_zero,mul_zero,sub_zero]
    exact mul_nonneg (kernel_gain_pos hd).le (sub_nonneg.mpr h)
  have hr : velocity δ η (Trigger.active y) ≤ 1 := by
    apply (velocity_upper hd hη (Trigger.active_nonneg _)).trans
    apply Real.sqrt_le_iff.mpr ⟨zero_le_one,?_⟩
    have hy : Trigger.active y ≤ 1/2 :=
      (min_le_right _ _).trans (max_le e (by norm_num))
    nlinarith only [hd,hu,hy]
  calc
    _ ≤ velocity δ η (Trigger.active y)*(Trigger.cut y-Trigger.cut z) := by
      rw [shape,shape,mul_sub]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right (sub_nonneg.mp h₀.1)
        (Trigger.cut_bin _).1) _
    _ ≤ _ := (mul_le_of_le_one_left (sub_nonneg.mpr (Trigger.cut_step h).1) hr).trans
      ((Trigger.cut_step h).2.trans (mul_le_mul_of_nonneg_right s (sub_nonneg.mpr h)))

theorem shape_bound (hd : 0 < δ) (hu : δ ≤ 1/8) (hη : 0 ≤ η) (y z : ℝ) :
    |shape δ η y - shape δ η z| ≤ kernelGain δ * |y-z| := by
  wlog h : z ≤ y generalizing y z
  · rw [abs_sub_comm,abs_sub_comm y]
    exact this _ _ (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr h),abs_sub_le_iff]
  exact ⟨shape_increasing_bound hd hη h,shape_decreasing_bound hd hu hη h⟩

theorem kernel_bound (hd : 0 < δ) (hu : δ ≤ 1/8) (hη : 0 ≤ η) (u v : ℝ × ℝ) :
    |kernel δ η u.1 u.2 - kernel δ η v.1 v.2| ≤ kernelGain δ * dist u v := by
  rw [kernel_shape,kernel_shape]
  apply (shape_bound hd hu hη _ _).trans
  apply mul_le_mul_of_nonneg_left _ (kernel_gain_pos hd).le
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  have hc := le_max_left |u.1 - v.1| |u.2 - v.2|
  have hh := le_max_right |u.1 - v.1| |u.2 - v.2|
  rw [abs_sub_le_iff] at hc hh ⊢
  constructor <;> linarith only [hc,hh]

end Kasumi.Selection

namespace Kasumi.Selection
open General Coupled Filter Set
open scoped Topology NNReal

variable {δ η K : ℝ}

theorem chord_continuous (hd : 0 < δ) :
    ContinuousAt (fun t : ℝ => chord (δ^2/3) δ (δ+t)) 0 := by
  unfold chord
  exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num; positivity)

theorem shape_difference (hd : 0 < δ) {t : ℝ} (ht : 0 < t)
    (hw : (2*δ+t)*t ≤ 1/4) :
    shape δ (δ/3) ((2*δ+t)*t) - shape δ (δ/3) 0 =
      t * chord (δ^2/3) δ (δ+t) := by
  let w := (2*δ+t)*t
  have hp : 0 ≤ w := by unfold w; positivity
  have hw' : w ≤ 1 := hw.trans (by norm_num)
  have e : Trigger.root δ w = δ+t := by
    rw [Trigger.root,Trigger.active,max_eq_left hp,min_eq_right hw',
      show δ^2+w = (δ+t)^2 by unfold w; ring,Real.sqrt_sq (by positivity)]
  have f : Trigger.root δ 0 = δ := by simp [Trigger.root,Trigger.active,Real.sqrt_sq hd.le]
  rw [shape,shape,Trigger.cut_active hw,Trigger.cut_active (by norm_num),mul_one,mul_one,
    velocity_active hd,velocity_active hd,e,f,show δ/3*δ=δ^2/3 by ring,
    ratio_step (by positivity) hd (by positivity),add_sub_cancel_left]

/-- Along opposite unit temperature changes the split has unit speed.
The diagonal ratio at the exactly tuned delay forces the full gain. -/
theorem shape_gain_lower (hd : 0 < δ) (hu : δ ≤ 1/8)
    (h : ∀ y, |shape δ (δ/3) y - shape δ (δ/3) 0| ≤ K * |y|) :
    kernelGain δ ≤ K := by
  have he := (chord_continuous hd).continuousWithinAt (s := Ioi 0) |>.tendsto
  have g : Continuous (fun t : ℝ => K*(2*δ+t)) := by fun_prop
  have ht := g.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have e : chord (δ^2/3) δ (δ+0) ≤ K*(2*δ+0) := by
    apply le_of_tendsto_of_tendsto he ht
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4)] with t h₀
    have p : (2*δ+t)*t ≤ 1/4 := by nlinarith only [hd,hu,h₀.1,h₀.2]
    have h₁ := (le_abs_self _).trans (h ((2*δ+t)*t))
    rw [shape_difference hd h₀.1 p,abs_of_pos (by have := h₀.1; positivity :
      0 < (2*δ+t)*t),mul_comm t,← mul_assoc] at h₁
    exact le_of_mul_le_mul_right h₁ h₀.1
  rw [add_zero,add_zero,chord_diag hd] at e
  rw [kernelGain,div_le_iff₀ (by positivity)]
  linarith

def response (b U Q δ : ℝ) (θ : Vec → ℝ) (x : X) (p : ℝ × ℝ) :=
  law b U Q δ θ x p.1 p.2

theorem kernel_split (δ η y : ℝ) :
    kernel δ η (Trigger.split y).1 (Trigger.split y).2 = shape δ η y := by
  simp only [Trigger.split,kernel_shape,show (1+y-(1+(1-y))+1)/2 = y by ring]

theorem kernel_sharp (hd : 0 < δ) (hu : δ ≤ 1/8) (K : ℝ≥0) :
    (∀ η ∈ Icc (0:ℝ) (1/4), LipschitzWith K (fun p : ℝ × ℝ => kernel δ η p.1 p.2)) ↔
      kernelGain δ ≤ K := by
  constructor
  · intro h
    apply shape_gain_lower hd hu
    intro y
    have e := (h (δ/3) ⟨by linarith,by linarith⟩).dist_le_mul (Trigger.split y) (Trigger.split 0)
    simpa only [Trigger.split_isometry,Real.dist_eq,kernel_split,sub_zero] using e
  intro h η hη
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [Real.dist_eq]
  exact (kernel_bound hd hu hη.1 u v).trans (mul_le_mul_of_nonneg_right h dist_nonneg)

def lawGain (δ : ℝ) := (3*Real.sqrt 3/16) * kernelGain δ

theorem law_gain_pos (hd : 0 < δ) : 0 < lawGain δ :=
  mul_pos (by positivity) (kernel_gain_pos hd)

variable (b U Q : ℝ) {θ : Vec → ℝ}

theorem law_bound (hd : 0 < δ) (hu : δ ≤ 1/8) (ht : ∀ y, 0 ≤ θ y)
    (x : X) (u v : ℝ × ℝ) :
    |law b U Q δ θ x u.1 u.2 - law b U Q δ θ x v.1 v.2| ≤ lawGain δ * dist u v := by
  rw [law,law,← mul_sub,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),lawGain,mul_assoc _ (kernelGain δ)]
  exact mul_le_mul (by linarith only [Trigger.speed_sharp b U Q x] :
    2*|Trigger.speed b U Q x| ≤ 3*Real.sqrt 3/16) (kernel_bound hd hu (ht _) u v)
    (abs_nonneg _) (by positivity)

theorem law_lipschitz (hd : 0 < δ) (hu : δ ≤ 1/8) (ht : ∀ y, 0 ≤ θ y) (x : X) :
    LipschitzWith (lawGain δ).toNNReal (response b U Q δ θ x) := by
  apply LipschitzWith.of_dist_le_mul
  rw [Real.coe_toNNReal _ (law_gain_pos hd).le]
  intro u v
  rw [Real.dist_eq]
  exact law_bound b U Q hd hu ht x u v

theorem law_sharp (hd : 0 < δ) (hu : δ ≤ 1/8) (K : ℝ≥0) :
    (∀ θ : Vec → ℝ, (∀ y, θ y ∈ Icc (0:ℝ) (1/4)) →
      ∀ x, LipschitzWith K (response b U Q δ θ x)) ↔ lawGain δ ≤ K := by
  constructor
  · intro h
    rw [lawGain,mul_comm,← le_div_iff₀ (by positivity)]
    apply shape_gain_lower hd hu
    intro y
    have e := (h (fun _ => δ/3) (fun _ => ⟨by linarith,by linarith⟩)
      (Trigger.peak U Q)).dist_le_mul (Trigger.split y) (Trigger.split 0)
    rw [Trigger.split_isometry,sub_zero,Real.dist_eq,response,response,law,law,kernel_split,
      kernel_split,Trigger.peak_speed,← mul_sub,abs_mul,abs_of_pos (by positivity),
      show 2*(3*Real.sqrt 3/32)=3*Real.sqrt 3/16 by ring,mul_comm (3*Real.sqrt 3/16)] at e
    rwa [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  intro h θ hθ x
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [Real.dist_eq]
  exact (law_bound b U Q hd hu (fun y => (hθ y).1) x u v).trans
    (mul_le_mul_of_nonneg_right h dist_nonneg)

end Kasumi.Selection

namespace Kasumi.Selection
open General Coupled
variable (b U Q : ℝ) {δ : ℝ} {θ : Vec → ℝ}

theorem path_c1 (hd : 0 < δ) (ht : ∀ y, 0 ≤ θ y) (hs : ContDiff ℝ 1 θ) :
    ContDiff ℝ 1 (path b U Q δ θ) := by
  have j := (hs.comp (Trigger.label_c1 b U Q)).prodMk (Trigger.amp_c1 b U Q)
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (state_c1 hd (ht (Trigger.label b U Q x)) (Trigger.amp_bounds b U Q x).1).comp x
    (j.contDiffAt (x := x))

theorem path_trace (hd : 0 < δ) (ht : ∀ y, 0 ≤ θ y) {x : X}
    (hx : x 0 = 0 ∨ Trigger.wall b U Q x) :
    path b U Q δ θ x = 0 := by
  rw [path,Trigger.amp_trace b U Q hx,state_zero hd (ht _)]

theorem path_cap (hd : 0 < δ) (hu : δ ≤ 1/8) (ht : ∀ y, 0 ≤ θ y) (x : X) :
    0 ≤ path b U Q δ θ x ∧ path b U Q δ θ x ≤ 1/8 := by
  obtain ⟨ha,hb⟩ := Trigger.amp_bounds b U Q x
  have h := state_bounds hd (ht (Trigger.label b U Q x)) ha
  exact ⟨h.1,h.2.trans (by
    nlinarith only [ha,hb,hu,mul_nonneg (sub_nonneg.mpr hu) ha])⟩

theorem path_bounds (hd : 0 < δ) (hu : δ ≤ 1/8) (ht : ∀ y, 0 ≤ θ y) (x : X) :
    0 ≤ path b U Q δ θ x ∧ path b U Q δ θ x ≤ 1/4 := by
  have h := path_cap b U Q hd hu ht x
  exact ⟨h.1,h.2.trans (by norm_num)⟩

theorem path_source (hd : 0 < δ) (hu : δ ≤ 1/8) (ht : ∀ y, 0 ≤ θ y) (x : X) :
    source b U Q δ θ (path b U Q δ θ) x =
      2*Trigger.speed b U Q x*velocity δ (θ (Trigger.label b U Q x)) (path b U Q δ θ x) := by
  have h := path_bounds b U Q hd hu ht x
  rw [source,law,kernel_state _ _ _ _ h.1 h.2]

theorem path_along (hd : 0 < δ) (ht : ∀ y, 0 ≤ θ y) (x : X) :
    HasDerivAt (fun s : ℝ => path b U Q δ θ (x + s • Trigger.tangent b U x))
      (2*Trigger.speed b U Q x*velocity δ (θ (Trigger.label b U Q x)) (path b U Q δ θ x)) 0 := by
  have a := Trigger.amp_along b U Q x
  have s := state_deriv hd (ht (Trigger.label b U Q x)) (Trigger.amp_bounds b U Q x).1
  simp only [path,Trigger.label_along]
  have s' : HasDerivAt (state δ (θ (Trigger.label b U Q x)))
      (2*velocity δ (θ (Trigger.label b U Q x))
        (state δ (θ (Trigger.label b U Q x)) (Trigger.amp b U Q x)))
      (Trigger.amp b U Q (x + (0:ℝ) • Trigger.tangent b U x)) := by
    simpa only [zero_smul,add_zero] using s
  apply (s'.comp 0 a).congr_deriv
  ring

theorem path_rate (hd : 0 < δ) (hu : δ ≤ 1/8) (ht : ∀ y, 0 ≤ θ y)
    (hs : ContDiff ℝ 1 θ) (x : X) :
    Carrier.rate b U (path b U Q δ θ) x = source b U Q δ θ (path b U Q δ θ) x := by
  rw [path_source b U Q hd hu ht]
  have df := (path_c1 b U Q hd ht hs).differentiable le_rfl x
  have h := HasDerivAt.unique (df.hasFDerivAt.hasLineDerivAt (Trigger.tangent b U x))
    (path_along b U Q hd ht x)
  simpa only [Carrier.rate,Trigger.tangent,dx,map_add,map_smul,smul_eq_mul] using h

end Kasumi.Selection

end

#print axioms Kasumi.Selection.kernel_shape
#print axioms Kasumi.Selection.kernel_shift
#print axioms Kasumi.Selection.kernel_state
#print axioms Kasumi.Selection.velocity_pos
#print axioms Kasumi.Selection.velocity_form
#print axioms Kasumi.Selection.velocity_upper
#print axioms Kasumi.Selection.velocity_lower
#print axioms Kasumi.Selection.velocity_deviation
#print axioms Kasumi.Selection.kernel_positive
#print axioms Kasumi.Selection.kernel_nonneg
#print axioms Kasumi.Selection.kernel_ordered
#print axioms Kasumi.Selection.kernel_deviation
#print axioms Kasumi.Selection.law_trace
#print axioms Kasumi.Selection.law_nonneg
#print axioms Kasumi.Selection.law_ordered
#print axioms Kasumi.Selection.entropy_production
#print axioms Kasumi.Selection.law_positive
#print axioms Kasumi.Selection.law_continuous
#print axioms Kasumi.Selection.source_continuous
#print axioms Kasumi.Selection.law_deviation
#print axioms Kasumi.Selection.ratio_step
#print axioms Kasumi.Selection.chord_pos
#print axioms Kasumi.Selection.chord_bound
#print axioms Kasumi.Selection.chord_diag
#print axioms Kasumi.Selection.velocity_active
#print axioms Kasumi.Selection.kernel_gain_pos
#print axioms Kasumi.Selection.velocity_step
#print axioms Kasumi.Selection.shape_increasing_bound
#print axioms Kasumi.Selection.shape_decreasing_bound
#print axioms Kasumi.Selection.shape_bound
#print axioms Kasumi.Selection.kernel_bound
#print axioms Kasumi.Selection.chord_continuous
#print axioms Kasumi.Selection.shape_difference
#print axioms Kasumi.Selection.shape_gain_lower
#print axioms Kasumi.Selection.kernel_split
#print axioms Kasumi.Selection.kernel_sharp
#print axioms Kasumi.Selection.law_gain_pos
#print axioms Kasumi.Selection.law_bound
#print axioms Kasumi.Selection.law_lipschitz
#print axioms Kasumi.Selection.law_sharp
#print axioms Kasumi.Selection.path_c1
#print axioms Kasumi.Selection.path_trace
#print axioms Kasumi.Selection.path_cap
#print axioms Kasumi.Selection.path_bounds
#print axioms Kasumi.Selection.path_source
#print axioms Kasumi.Selection.path_along
#print axioms Kasumi.Selection.path_rate
