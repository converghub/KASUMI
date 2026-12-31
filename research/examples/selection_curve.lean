import selection_law

/-! Sharp uniform deviation of the regular laws from the singular law.
Test the zero-transfer split and, for small seeds, the critical split
specified by a cubic with one root in the given bracket. Both tests
use strictly ordered positive temperatures. -/
noncomputable section

namespace Kasumi.Selection
open Set

/-- Set d = δ², s = δ/4. This decreasing index has the sign of the
derivative of the discrepancy for all t > d. -/
def balanceIndex (d s t : ℝ) :=
  (d-2*s)*t + (6*d*s-3*s^2) + (9*d*s^2+4*s^3)/t + s^4/t^2

def balancePoly (d s t : ℝ) :=
  (d-2*s)*t^3 + (6*d*s-3*s^2)*t^2 + (9*d*s^2+4*s^3)*t + s^4

variable {d s t : ℝ}

theorem index_poly (d s : ℝ) (ht : 0 < t) : balanceIndex d s t * t^2 = balancePoly d s t := by
  unfold balanceIndex balancePoly
  field_simp
  ring

theorem index_factor (d s t : ℝ) :
    balancePoly d s t = (t+s)^4 - (t-d)*t*(t+3*s)^2 := by
  unfold balancePoly
  ring

theorem index_decreases (hs : 0 < s) (hd : 0 ≤ d) (hu : d ≤ s/4) :
    StrictAntiOn (balanceIndex d s) (Ioi 0) := by
  intro x hx y hy h
  have hx' : 0 < x := hx
  have f := mul_lt_mul_of_neg_left h (show d-2*s < 0 by linarith)
  have g := div_le_div_of_nonneg_left
    (show 0 ≤ 9*d*s^2+4*s^3 by positivity) hx' h.le
  have j := div_le_div_of_nonneg_left (show 0 ≤ s^4 by positivity)
    (show 0 < x^2 by positivity) (pow_le_pow_left₀ hx'.le h.le 2)
  unfold balanceIndex
  linarith only [f,g,j]

theorem index_critical (hs : 0 < s) (hd : 0 ≤ d) (hu : d ≤ s/4) :
    ∃! t, t ∈ Icc s (2*s) ∧ balancePoly d s t = 0 := by
  have h₁ : 0 ≤ balancePoly d s s := by
    rw [index_factor,show (s+s)^4-(s-d)*s*(s+3*s)^2=16*d*s^3 by ring]
    positivity
  have h₂ : balancePoly d s (2*s) ≤ 0 := by
    rw [index_factor,show (2*s+s)^4-(2*s-d)*(2*s)*(2*s+3*s)^2=(50*d-19*s)*s^3 by ring]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have f : Continuous (balancePoly d s) := by unfold balancePoly; fun_prop
  obtain ⟨r,hr,er⟩ := intermediate_value_Icc' (by linarith : s ≤ 2*s)
    f.continuousOn (show 0 ∈ Icc (balancePoly d s (2*s)) (balancePoly d s s) from ⟨h₂,h₁⟩)
  have zero {t : ℝ} (hp : 0 < t) (he : balancePoly d s t = 0) : balanceIndex d s t = 0 :=
    (mul_eq_zero.mp ((index_poly d s hp).trans he)).resolve_right (by positivity)
  refine ⟨r,⟨hr,er⟩,?_⟩
  rintro t ⟨ht,he⟩
  have hp := hs.trans_le ht.1
  have hq := hs.trans_le hr.1
  exact (index_decreases hs hd hu).injOn hp hq ((zero hp he).trans (zero hq er).symm)

def peakTime (d s : ℝ) : ℝ :=
  if h : 0 < s ∧ 0 ≤ d ∧ d ≤ s/4 then (index_critical h.1 h.2.1 h.2.2).exists.choose else s

theorem peak_time (hs : 0 < s) (hd : 0 ≤ d) (hu : d ≤ s/4) :
    peakTime d s ∈ Icc s (2*s) ∧ balanceIndex d s (peakTime d s) = 0 := by
  have h : 0 < s ∧ 0 ≤ d ∧ d ≤ s/4 := ⟨hs,hd,hu⟩
  rw [peakTime,dif_pos h]
  have k := (index_critical h.1 h.2.1 h.2.2).exists.choose_spec
  have p := hs.trans_le k.1.1
  exact ⟨k.1,(mul_eq_zero.mp ((index_poly d s p).trans k.2)).resolve_right (by positivity)⟩

end Kasumi.Selection

namespace Kasumi.Selection
open Set

def defect (d s t : ℝ) := Real.sqrt (t-d) - (Real.sqrt t)^3/(t+s)

def defectSlope (d s t : ℝ) :=
  1/(2*Real.sqrt (t-d)) - Real.sqrt t*(t+3*s)/(2*(t+s)^2)

variable {d s t : ℝ}

theorem defect_cont (hs : 0 < s) (hd : 0 ≤ d) :
    ContinuousOn (defect d s) (Ici d) := by
  refine (show Continuous (fun t : ℝ => Real.sqrt (t-d)) by fun_prop).continuousOn.sub
    (ContinuousOn.div (f := fun t => (Real.sqrt t)^3) (g := fun t => t+s)
      (by fun_prop) (by fun_prop) ?_)
  intro t ht
  exact (add_pos_of_nonneg_of_pos (hd.trans ht) hs).ne'

theorem defect_rate (hs : 0 < s) (hd : 0 ≤ d) (ht : d < t) :
    HasDerivAt (defect d s) (defectSlope d s t) t := by
  have hp := hd.trans_lt ht
  have f := ((hasDerivAt_id' t).sub_const d).sqrt (sub_pos.mpr ht).ne'
  have g := (((hasDerivAt_id' t).sqrt hp.ne').pow 3).div
    ((hasDerivAt_id' t).add_const s) (by positivity)
  apply (f.sub g).congr_deriv
  rw [defectSlope]
  congr 1
  norm_num
  have hr := Real.sqrt_pos.mpr hp
  field_simp
  ring_nf
  simp only [show Real.sqrt t ^ 4 = t^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hp.le],
    Real.sq_sqrt hp.le]
  ring

theorem slope_sign (hs : 0 < s) (hd : 0 ≤ d) (ht : d < t) :
    (0 ≤ defectSlope d s t ↔ 0 ≤ balanceIndex d s t) ∧
      (defectSlope d s t ≤ 0 ↔ balanceIndex d s t ≤ 0) := by
  have hp := hd.trans_lt ht
  have ha : 0 < 2*Real.sqrt (t-d) := by have := sub_pos.mpr ht; positivity
  have hb : 0 < 2*(t+s)^2 := by positivity
  let l := Real.sqrt t*(t+3*s)*(2*Real.sqrt (t-d))
  let u := (1:ℝ)*(2*(t+s)^2)
  have hl : 0 ≤ l := by unfold l; positivity
  have hu : 0 ≤ u := by unfold u; positivity
  have e : u^2-l^2 = 4*(balanceIndex d s t*t^2) := by
    rw [index_poly d s hp,index_factor]
    simp only [u,l,mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt (sub_nonneg.mpr ht.le)]
    ring
  have j : 0 < t^2 := by positivity
  unfold defectSlope
  rw [sub_nonneg,sub_nonpos,div_le_div_iff₀ hb ha,div_le_div_iff₀ ha hb]
  change (l ≤ u ↔ _) ∧ (u ≤ l ↔ _)
  rw [← sq_le_sq₀ hl hu,← sq_le_sq₀ hu hl]
  constructor
  · rw [← sub_nonneg,e]
    constructor
    · intro h
      exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_right h (by norm_num : (0:ℝ)<4)) j
    exact fun h => by positivity
  rw [← sub_nonpos,e]
  constructor
  · intro h
    exact nonpos_of_mul_nonpos_left (nonpos_of_mul_nonpos_right h (by norm_num : (0:ℝ)<4)) j
  exact fun h => mul_nonpos_of_nonneg_of_nonpos (by norm_num) (mul_nonpos_of_nonpos_of_nonneg h j.le)

theorem defect_max (hs : 0 < s) (hd : 0 ≤ d) (hu : d ≤ s/4) (ht : d ≤ t) :
    defect d s t ≤ defect d s (peakTime d s) := by
  let p := peakTime d s
  obtain ⟨hp,hz⟩ := peak_time hs hd hu
  have hdp : d < p := lt_of_lt_of_le (by linarith : d < s) hp.1
  have hp' := hd.trans_lt hdp
  have mono := (index_decreases hs hd hu).antitoneOn
  rcases le_total t p with h|h
  · have m : MonotoneOn (defect d s) (Icc d p) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := defectSlope d s)
        (convex_Icc _ _) ((defect_cont hs hd).mono Icc_subset_Ici_self) ?_ ?_
      · rw [interior_Icc]
        exact fun u h => (defect_rate hs hd h.1).hasDerivWithinAt
      rw [interior_Icc]
      intro u hu'
      exact (slope_sign hs hd hu'.1).1.mpr
        (hz.symm.le.trans (mono (hd.trans_lt hu'.1) hp' hu'.2.le))
    exact m ⟨ht,h⟩ ⟨hdp.le,le_rfl⟩ h
  have m : AntitoneOn (defect d s) (Ici p) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := defectSlope d s)
      (convex_Ici _) ((defect_cont hs hd).mono (Ici_subset_Ici.mpr hdp.le)) ?_ ?_
    · rw [interior_Ici]
      exact fun u h => (defect_rate hs hd (hdp.trans h)).hasDerivWithinAt
    rw [interior_Ici]
    intro u hu'
    have hpu : p < u := hu'
    exact (slope_sign hs hd (hdp.trans hpu)).2.mpr
      ((mono hp' (hp'.trans hpu) hpu.le).trans_eq hz)
  exact m (show p ≤ p from le_rfl) h h

end Kasumi.Selection

namespace Kasumi.Selection
open Set

def peakInput (δ : ℝ) := peakTime (δ^2) (δ/4) - δ^2

def peakDefect (δ : ℝ) := defect (δ^2) (δ/4) (peakTime (δ^2) (δ/4))

def kernelError (δ : ℝ) :=
  if δ ≤ 1/16 then max δ (peakDefect δ) else δ

variable {δ η w : ℝ}

theorem small_case (hd : 0 < δ) (hu : δ ≤ 1/16) : δ^2 ≤ δ/4/4 := by
  nlinarith only [hd,hu]

theorem peak_input (hd : 0 < δ) (hu : δ ≤ 1/16) :
    peakInput δ ∈ Icc 0 (1/4) := by
  have h := (peak_time (by positivity) (sq_nonneg δ) (small_case hd hu)).1
  unfold peakInput
  constructor <;> linarith only [hd,hu,h.1,h.2,sq_nonneg δ,small_case hd hu]

theorem seed_le_error (δ : ℝ) : δ ≤ kernelError δ := by
  unfold kernelError
  split_ifs
  · exact le_max_left _ _
  exact le_rfl

theorem velocity_decreasing (hd : 0 < δ) (ht : 0 ≤ η) (hv : η ≤ 1/4) (hw : 0 ≤ w) :
    velocity δ (1/4) w ≤ velocity δ η w := by
  unfold velocity
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hv hd.le))

theorem velocity_defect (δ w : ℝ) :
    Real.sqrt w - velocity δ (1/4) w = defect (δ^2) (δ/4) (δ^2+w) := by
  rw [velocity,defect,add_sub_cancel_left,show 1/4*δ = δ/4 by ring]

theorem peak_defect (δ : ℝ) :
    peakDefect δ = Real.sqrt (peakInput δ) - velocity δ (1/4) (peakInput δ) := by
  rw [velocity_defect,peakInput,add_sub_cancel,peakDefect]

theorem all_velocities (hd : 0 < δ) (ht : 0 ≤ η) (hv : η ≤ 1/4) (hw : 0 ≤ w) :
    |velocity δ η w-Real.sqrt w| ≤ kernelError δ := by
  by_cases h : δ ≤ 1/16
  · rw [kernelError,if_pos h,abs_sub_le_iff]
    constructor
    · refine le_trans ?_ (le_max_left _ _)
      have h₁ : Real.sqrt (δ^2+w) ≤ δ+Real.sqrt w := by
        apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
        nlinarith only [Real.sq_sqrt hw,mul_nonneg hd.le (Real.sqrt_nonneg w)]
      linarith only [h₁,velocity_upper hd ht hw]
    refine le_trans ?_ (le_max_right _ _)
    refine (sub_le_sub_left (velocity_decreasing hd ht hv hw) _).trans ?_
    rw [velocity_defect]
    exact defect_max (by positivity) (sq_nonneg δ) (small_case hd h) (le_add_of_nonneg_right hw)
  apply (velocity_deviation hd ht hw).trans
  refine (max_le le_rfl ?_).trans (seed_le_error δ)
  have p : Real.sqrt (η*δ) ≤ 2*δ := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith only [hd,lt_of_not_ge h,mul_le_mul_of_nonneg_right hv hd.le]
  linarith

theorem shape_error (hd : 0 < δ) (ht : 0 ≤ η) (hv : η ≤ 1/4) (y : ℝ) :
    |shape δ η y - Trigger.shape 0 y| ≤ kernelError δ := by
  rw [shape,Trigger.shape,Trigger.root,zero_pow (by decide : 2 ≠ 0),zero_add,
    ← sub_mul,abs_mul,abs_of_nonneg (Trigger.cut_bin _).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Trigger.cut_bin _).2).trans
    (all_velocities hd ht hv (Trigger.active_nonneg _))

theorem shape_zero (hd : 0 < δ) :
    |shape δ 0 0-Trigger.shape 0 0| = δ := by
  have h : Trigger.active 0 = 0 := by norm_num [Trigger.active]
  rw [shape,Trigger.shape,Trigger.root,h,Trigger.cut_active (by norm_num),velocity]
  simp only [add_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),Real.sqrt_zero,
    Real.sqrt_sq hd.le,mul_one,sub_zero,abs_of_pos (by positivity : 0 < δ^3/δ^2)]
  field_simp
  ring

theorem shape_peak (hd : 0 < δ) (hu : δ ≤ 1/16) :
    Trigger.shape 0 (peakInput δ) - shape δ (1/4) (peakInput δ) = peakDefect δ := by
  obtain ⟨hp,hp'⟩ := peak_input hd hu
  have e : Trigger.active (peakInput δ) = peakInput δ :=
    by rw [Trigger.active,max_eq_left hp,min_eq_right (by linarith)]
  rw [shape,Trigger.shape,Trigger.root,e,Trigger.cut_active hp',zero_pow (by decide : 2 ≠ 0),
    zero_add,mul_one,mul_one,peak_defect]

theorem kernel_attained (hd : 0 < δ) :
    ∃ η ∈ Icc (0:ℝ) (1/4), ∃ y ∈ Icc (0:ℝ) (1/4),
      |shape δ η y - Trigger.shape 0 y| = kernelError δ := by
  by_cases e : kernelError δ = δ
  · exact ⟨0,⟨le_rfl,by norm_num⟩,0,⟨le_rfl,by norm_num⟩,(shape_zero hd).trans e.symm⟩
  have hu : δ ≤ 1/16 := by
    by_contra h
    exact e (if_neg h)
  have p : δ < peakDefect δ := lt_of_not_ge fun h => e ((if_pos hu).trans (max_eq_left h))
  refine ⟨1/4,⟨by norm_num,le_rfl⟩,_,peak_input hd hu,?_⟩
  rw [abs_sub_comm,shape_peak hd hu,abs_of_pos (hd.trans p),kernelError,if_pos hu,
      max_eq_right p.le]

end Kasumi.Selection

namespace Kasumi.Selection
open General Coupled Set Filter
open scoped Topology

variable {δ η : ℝ}

theorem trigger_split (y : ℝ) : ((Trigger.split y).1-(Trigger.split y).2+1)/2 = y := by
  simp only [Trigger.split]
  ring

theorem kernel_majorant (hd : 0 < δ) : kernelError δ ≤ margin δ := by
  obtain ⟨η,hη,y,_,e⟩ := kernel_attained hd
  have g := kernel_deviation hd hη.1 (Trigger.split y).1 (Trigger.split y).2
  rw [kernel_split,trigger_split,e] at g
  apply g.trans (max_le_max le_rfl ?_)
  have h : Real.sqrt (η*δ) ≤ Real.sqrt δ/2 := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith only [mul_le_mul_of_nonneg_right hη.2 hd.le,Real.sq_sqrt hd.le]
  linarith

def lawRadius (δ : ℝ) := (3*Real.sqrt 3/16) * kernelError δ

theorem radius_pos (hd : 0 < δ) : 0 < lawRadius δ :=
  mul_pos (by positivity) (hd.trans_le (seed_le_error δ))

theorem radius_bound (hd : 0 < δ) : lawRadius δ ≤ lawError δ :=
  mul_le_mul_of_nonneg_left (kernel_majorant hd) (by positivity)

theorem high_seed (hd : 1/16 ≤ δ) : lawRadius δ = 3*Real.sqrt 3/16 * δ := by
  have g : 0 < δ := by linarith
  have h : Real.sqrt δ ≤ 4*δ := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith
  have a := kernel_majorant g
  rw [margin,max_eq_left (by linarith : Real.sqrt δ/4 ≤ δ)] at a
  rw [lawRadius,le_antisymm a (seed_le_error δ)]

variable (b U Q : ℝ)

theorem radius_valid (hd : 0 < δ) {θ : Vec → ℝ} (ht : ∀ y, θ y ∈ Icc (0:ℝ) (1/4))
    (x : X) (u v : ℝ) :
    |law b U Q δ θ x u v - Trigger.law b U Q 0 x u v| ≤ lawRadius δ := by
  rw [law,Trigger.law_shape,← mul_sub,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    kernel_shape]
  have h := ht (Trigger.label b U Q x)
  exact mul_le_mul (by linarith only [Trigger.speed_sharp b U Q x] :
    2*|Trigger.speed b U Q x| ≤ 3*Real.sqrt 3/16) (shape_error hd h.1 h.2 _)
    (abs_nonneg _) (by positivity)

/-- An extremum at positive, ordered temperatures. The delay profile
may be constant, so relaxing smoothness of the profile cannot increase
the maximal discrepancy. -/
theorem radius_attained (hd : 0 < δ) :
    ∃ η ∈ Icc (0:ℝ) (1/4), ∃ u v : ℝ, 0 < u ∧ u < v ∧
      |law b U Q δ (fun _ => η) (Trigger.peak U Q) u v -
        Trigger.law b U Q 0 (Trigger.peak U Q) u v| = lawRadius δ := by
  obtain ⟨η,hη,y,hy,e⟩ := kernel_attained hd
  refine ⟨η,hη,(Trigger.split y).1,(Trigger.split y).2,?_,?_,?_⟩
  · simp only [Trigger.split]; linarith only [hy.1]
  · simp only [Trigger.split]; linarith only [hy.2]
  rw [law,Trigger.law_shape,kernel_split,trigger_split,← mul_sub,abs_mul,e,
    Trigger.peak_speed,abs_of_pos (by positivity),lawRadius]
  ring

theorem radius_optimal (hd : 0 < δ) (r : ℝ) :
    (∀ θ : Vec → ℝ, (∀ y, θ y ∈ Icc (0:ℝ) (1/4)) → ∀ x u v,
      |law b U Q δ θ x u v - Trigger.law b U Q 0 x u v| ≤ r) ↔ lawRadius δ ≤ r := by
  constructor
  · intro h
    obtain ⟨η,hη,u,v,_,_,he⟩ := radius_attained b U Q hd
    exact he.symm.trans_le (h (fun _ => η) (fun _ => hη) _ u v)
  exact fun h θ ht x u v => (radius_valid b U Q hd ht x u v).trans h

theorem error_limit :
    Tendsto lawError (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous lawError := by unfold lawError margin; fun_prop
  simpa only [lawError,margin,Real.sqrt_zero,zero_div,max_self,mul_zero] using
    h.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto

theorem radius_limit :
    Tendsto lawRadius (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ error_limit
  · filter_upwards [self_mem_nhdsWithin] with d hd using (radius_pos hd).le
  filter_upwards [self_mem_nhdsWithin] with d hd using radius_bound hd

theorem uniform_laws {Θ : ℝ → Vec → ℝ}
    (h : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ y, Θ d y ∈ Icc (0:ℝ) (1/4)) :
    TendstoUniformly (fun d (z : X × ℝ × ℝ) => law b U Q d (Θ d) z.1 z.2.1 z.2.2)
      (fun z => Trigger.law b U Q 0 z.1 z.2.1 z.2.2) (𝓝[>] 0) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,h,radius_limit.eventually_lt_const hε] with d hd ht he
  intro z
  rw [Real.dist_eq,abs_sub_comm]
  exact (radius_valid b U Q hd ht _ _ _).trans_lt he

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter
open scoped Topology

variable {δ : ℝ}

/-- At t = δ / 4 the clipped law is in the active interval and the
deviation is already asymptotically maximal. -/
theorem asymptotic_input (hd : 0 < δ) (hu : δ ≤ 1/16) :
    let w := δ*(1/4-δ)
    Trigger.shape 0 w - shape δ (1/4) w = Real.sqrt δ * (Real.sqrt (1/4-δ)-1/4) := by
  intro w
  have h : 0 ≤ w := mul_nonneg hd.le (by linarith)
  have g : w ≤ 1/4 := by unfold w; nlinarith
  have ha : Trigger.active w = w :=
    by rw [Trigger.active,max_eq_left h,min_eq_right (by linarith)]
  rw [shape,Trigger.shape,Trigger.root,ha,Trigger.cut_active g,
    zero_pow (by decide : 2 ≠ 0),zero_add,mul_one,mul_one]
  have he : velocity δ (1/4) w = Real.sqrt δ/4 := by
    have e : Real.sqrt (δ/4) = Real.sqrt δ/2 := by
      apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
      rw [div_pow,Real.sq_sqrt hd.le]
      norm_num
    rw [velocity,show δ^2+w=δ/4 by unfold w; ring,e,pow_succ _ 2,div_pow,Real.sq_sqrt hd.le]
    field_simp
    ring
  rw [he,show Real.sqrt w = Real.sqrt δ*Real.sqrt (1/4-δ) from Real.sqrt_mul hd.le _]
  ring

theorem normalized_kernel (hd : 0 < δ) (hu : δ ≤ 1/16) :
    Real.sqrt (1/4-δ)-1/4 ≤ kernelError δ/Real.sqrt δ ∧ kernelError δ/Real.sqrt δ ≤ 1/4 := by
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · have a := shape_error hd (by norm_num) (le_refl (1/4:ℝ)) (δ*(1/4-δ))
    rw [abs_sub_comm,asymptotic_input hd hu] at a
    rw [mul_comm]
    exact (le_abs_self _).trans a
  · have g : 4*δ ≤ Real.sqrt δ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt hd.le]
      nlinarith only [hd,hu]
    refine (kernel_majorant hd).trans ?_
    rw [margin,max_eq_right (by linarith : δ ≤ Real.sqrt δ/4)]
    exact le_of_eq (by ring)

theorem kernel_limit :
    Tendsto (fun δ => kernelError δ/Real.sqrt δ) (𝓝[>] 0) (𝓝 (1/4)) := by
  have hc : Continuous (fun δ : ℝ => Real.sqrt (1/4-δ)-1/4) := by fun_prop
  have r : Real.sqrt (1/4) = 1/2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have h : Tendsto (fun δ : ℝ => Real.sqrt (1/4-δ)-1/4) (𝓝[>] 0) (𝓝 (1/4)) := by
    have a := hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
    rw [sub_zero,r,show (1:ℝ)/2-1/4=1/4 by norm_num] at a
    exact a
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    (Filter.eventually_of_mem (Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1/16))
      (fun _ t => (normalized_kernel t.1 t.2).1))
    (Filter.eventually_of_mem (Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1/16))
      (fun _ t => (normalized_kernel t.1 t.2).2))

theorem radius_asymptotic :
    Tendsto (fun δ => lawRadius δ/Real.sqrt δ) (𝓝[>] 0) (𝓝 (3*Real.sqrt 3/64)) := by
  have h := kernel_limit.const_mul (3*Real.sqrt 3/16)
  rw [show (3*Real.sqrt 3/16)*(1/4)=3*Real.sqrt 3/64 by ring] at h
  simpa only [lawRadius,mul_div_assoc] using h

end Kasumi.Selection

end

#print axioms Kasumi.Selection.index_poly
#print axioms Kasumi.Selection.index_factor
#print axioms Kasumi.Selection.index_decreases
#print axioms Kasumi.Selection.index_critical
#print axioms Kasumi.Selection.peak_time
#print axioms Kasumi.Selection.defect_cont
#print axioms Kasumi.Selection.defect_rate
#print axioms Kasumi.Selection.slope_sign
#print axioms Kasumi.Selection.defect_max
#print axioms Kasumi.Selection.small_case
#print axioms Kasumi.Selection.peak_input
#print axioms Kasumi.Selection.seed_le_error
#print axioms Kasumi.Selection.velocity_decreasing
#print axioms Kasumi.Selection.velocity_defect
#print axioms Kasumi.Selection.peak_defect
#print axioms Kasumi.Selection.all_velocities
#print axioms Kasumi.Selection.shape_error
#print axioms Kasumi.Selection.shape_zero
#print axioms Kasumi.Selection.shape_peak
#print axioms Kasumi.Selection.kernel_attained
#print axioms Kasumi.Selection.trigger_split
#print axioms Kasumi.Selection.kernel_majorant
#print axioms Kasumi.Selection.radius_pos
#print axioms Kasumi.Selection.radius_bound
#print axioms Kasumi.Selection.high_seed
#print axioms Kasumi.Selection.radius_valid
#print axioms Kasumi.Selection.radius_attained
#print axioms Kasumi.Selection.radius_optimal
#print axioms Kasumi.Selection.error_limit
#print axioms Kasumi.Selection.radius_limit
#print axioms Kasumi.Selection.uniform_laws
#print axioms Kasumi.Selection.asymptotic_input
#print axioms Kasumi.Selection.normalized_kernel
#print axioms Kasumi.Selection.kernel_limit
#print axioms Kasumi.Selection.radius_asymptotic
