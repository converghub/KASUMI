import transport_plateau

/-! Sharp least radii at all row tolerances via a scalar envelope.

The setting is the two co-moving exchange carriers on the material
tube from transport_transition. For 0 < δ ≤ 1/4, ε ≥ 0 both least
uniform transfer radii equal maxima over one real label at time one.
A time change controls the upper deviation under the range constraint.
A finite smooth partition in label space realises the lower bounds
at every smaller tolerance with exact interpolation at a chosen label.
The maximum in label space is attained. The continuum certificate
does not assert that an extremal C¹ field always attains the radius. -/

noncomputable section
namespace Kasumi.TransportEnvelope
open Set Coupled General

section Dynamics

open TransportBound TransportScale TransportTransition TransportPlateau

variable {δ α β σ r t ε η : ℝ} {q : Bool}

/-- q=false allows signed rates. q=true clips negative rates at zero. -/
def clip (q : Bool) (u : ℝ) := if q then max u 0 else u

def source (δ α t y : ℝ) := α * flow δ 0 t y

def dynamics (q : Bool) (δ α σ t y : ℝ) :=
  clip q (source δ α t y + σ)

def target (δ α t : ℝ) := lift δ (α*amplitude t)

def growth (δ : ℝ) := Real.exp (Trigger.gain δ)

theorem growth_pos (δ : ℝ) : 0 < growth δ := Real.exp_pos _

theorem clip_short (q : Bool) (x y : ℝ) : |clip q x-clip q y| ≤ |x-y| := by
  cases q
  · exact le_rfl
  exact abs_max_sub_max_le_abs x y _

theorem clip_mono (q : Bool) : Monotone (clip q) := by
  intro x y h
  cases q
  · exact h
  exact max_le_max h le_rfl

theorem clip_exact (q : Bool) {x : ℝ} (h : 0 ≤ x) : clip q x = x := by
  cases q
  · rfl
  exact max_eq_left h

theorem magnitude (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) :
    |flow δ 0 t x| ≤ 1 := by
  simpa only [Real.norm_eq_abs,abs_zero,add_zero] using flow_bound hd 0 ht x

theorem source_nonneg (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) : 0 ≤ source δ α t x := by
  rw [source,flow,add_zero]
  exact mul_nonneg ha.1 (mul_nonneg (mul_nonneg zero_le_two (speed_range ht).1)
    (shape_range hd _).1)

theorem drift (hd : 0 < δ) (ha : α ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (x y : ℝ) :
    |source δ α t x - source δ α t y| ≤ Trigger.gain δ * |x-y| := by
  rw [source,source,← mul_sub,abs_mul,abs_of_nonneg ha.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans (flow_lip hd 0 ht _ _)

theorem source_diff (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (x y : ℝ) (β : ℝ) :
    |source δ α t x - source δ β t y| ≤ Trigger.gain δ * |x-y| + |α-β| := by
  apply le_trans (abs_sub_le _ (source δ α t y) _)
  apply add_le_add (drift hd.1 ha ht _ _)
  rw [source,source,← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (magnitude hd ht y)

theorem perturb (q : Bool) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (x y β σ r : ℝ) :
    |dynamics q δ α σ t x - dynamics q δ β r t y| ≤
      Trigger.gain δ * |x-y| + (|α-β|+|σ-r|) := by
  apply le_trans (clip_short q _ _)
  rw [add_sub_add_comm,← add_assoc]
  exact (abs_add_le _ _).trans (add_le_add (source_diff hd ha ht _ _ β) le_rfl)

theorem rate_lip (q : Bool) (hd : 0 < δ) (ha : α ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (σ : ℝ) :
    LipschitzWith (Trigger.gain δ).toNNReal (dynamics q δ α σ t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (Trigger.gain_nonneg _)]
  apply le_trans (clip_short q _ _)
  rw [add_sub_add_right_eq_sub]
  exact drift hd ha ht x y

theorem rate_cont (q : Bool) (hd : 0 < δ) (α σ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun t => dynamics q δ α σ t (f t)) := by
  have k : Continuous (fun t => source δ α t (f t)+σ) :=
    (continuous_const.mul (flow_cont hd 0 hf)).add continuous_const
  cases q
  · exact k
  exact k.max continuous_const

theorem ode_data (q : Bool) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (σ : ℝ) : IsPicardLindelof (dynamics q δ α σ) 0 0 1 0
      (Trigger.gain δ).toNNReal (1+|σ|) (1+|σ|) where
  ht₀ := left_mem_Icc.mpr zero_le_one
  hR := by positivity
  lipschitz _ ht := (rate_lip q hd.1 ha ht σ).lipschitzOnWith
  cont x _ := (rate_cont q hd.1 α σ (f:=fun _ => x) continuous_const).continuousOn
  norm_le t ht x _ := by
    rw [Real.norm_eq_abs,dynamics]
    have k := clip_short q (source δ α t x + σ) 0
    rw [clip_exact _ le_rfl,sub_zero,sub_zero] at k
    apply le_trans k
    apply le_trans (abs_add_le _ _)
    rw [source,abs_mul,abs_of_nonneg ha.1]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) ha.2).trans (magnitude hd ht x)) le_rfl
  C_mul_le_R := by simp

def profile (q : Bool) (δ α σ : ℝ) : ℝ → ℝ :=
  if q = true ∧ α = 0 ∧ σ ≤ 0 then 0 else
  if h : δ ∈ Ioc (0:ℝ) (1/4) ∧ α ∈ Icc (0:ℝ) 1 then
    Classical.choose (exists_ode (ode_data q h.1 h.2 σ) (rate_cont q h.1.1 α σ)) else 0

theorem profile_law (q : Bool) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (σ : ℝ) : ODE (dynamics q δ α σ) (profile q δ α σ) := by
  rw [profile]
  split
  · rename_i k
    obtain ⟨rfl,rfl,g⟩ := k
    refine ⟨contDiff_const,rfl,?_⟩
    intro s _
    simp only [dynamics,source,zero_mul,zero_add,clip,if_true,max_eq_right g]
    exact hasDerivAt_const _ _
  rw [dif_pos (And.intro hd ha)]
  exact Classical.choose_spec (exists_ode (ode_data q hd ha σ) (rate_cont q hd.1 α σ))

end Dynamics

section Stability

open TransportBound TransportScale TransportTransition TransportPlateau

variable {δ α β σ r t ε η : ℝ} {q : Bool}

theorem profile_est (q : Bool) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (ha : α ∈ Icc (0:ℝ) 1) (hb : β ∈ Icc (0:ℝ) 1) (σ r : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) :
    profile q δ α σ t - profile q δ β r t ≤ growth δ*(|α-β|+|σ-r|) := by
  have a := profile_law q hd ha σ
  have b := profile_law q hd hb r
  have k := Trigger.gain_nonneg δ
  have e := add_nonneg (abs_nonneg (α-β)) (abs_nonneg (σ-r))
  have o (s) (hs : s ∈ Icc (0:ℝ) 1) (g : 0 < profile q δ α σ s - profile q δ β r s) :
      dynamics q δ α σ s (profile q δ α σ s) - dynamics q δ β r s (profile q δ β r s) ≤
        Trigger.gain δ*(profile q δ α σ s-profile q δ β r s)+(|α-β|+|σ-r|) := by
    have m := (le_abs_self _).trans
      (perturb q hd ha hs (profile q δ α σ s) (profile q δ β r s) β σ r)
    rw [abs_of_pos g] at m
    exact m
  have h := compare (f := fun s => profile q δ α σ s-profile q δ β r s) k e
    (fun s hs => (a.rate s hs).sub (b.rate s hs)) (by simp [a.zero,b.zero]) o ht
  exact h.trans (mul_le_mul (Real.exp_le_exp.mpr (mul_le_of_le_one_right k ht.2))
    (mul_le_of_le_one_right e ht.2) (mul_nonneg e ht.1) (growth_pos _).le)

theorem stability (q : Bool) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (ha : α ∈ Icc (0:ℝ) 1) (hb : β ∈ Icc (0:ℝ) 1) (σ r : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) :
    |profile q δ α σ t - profile q δ β r t| ≤ growth δ*(|α-β|+|σ-r|) := by
  refine abs_sub_le_iff.mpr ⟨profile_est q hd ha hb σ r ht,?_⟩
  rw [abs_sub_comm α β,abs_sub_comm σ r]
  exact profile_est q hd hb ha r σ ht

theorem profile_label (q : Bool) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (ha : α ∈ Icc (0:ℝ) 1) (hb : β ∈ Icc (0:ℝ) 1) (σ : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) :
    |profile q δ α σ t - profile q δ β σ t| ≤ growth δ*|α-β| := by
  simpa only [sub_self,abs_zero,add_zero] using stability q hd ha hb σ σ ht

theorem profile_cont (q : Bool) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (σ : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ContinuousOn (fun a => profile q δ a σ t) (Icc (0:ℝ) 1) := by
  have k : LipschitzOnWith (growth δ).toNNReal (fun a => profile q δ a σ t) (Icc (0:ℝ) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (growth_pos _).le]
    exact profile_label q hd hx hy σ ht
  exact k.continuousOn

theorem parameter_cont (q : Bool) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (ha : α ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    Continuous (fun s => profile q δ α s t) := by
  have k : LipschitzWith (growth δ).toNNReal (fun s => profile q δ α s t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (growth_pos _).le]
    simpa only [sub_self,abs_zero,zero_add] using stability q hd ha ha x y ht
  exact k.continuous

variable {x y f g : ℝ → ℝ}

theorem comparison (q : Bool) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (σ : ℝ)
    (a : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt x (f s) s)
    (b : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt y (g s) s)
    (h : ∀ s ∈ Icc (0:ℝ) 1, f s ≤ dynamics q δ α σ s (x s))
    (k : ∀ s ∈ Icc (0:ℝ) 1, dynamics q δ α σ s (y s) ≤ g s)
    (h0 : x 0 ≤ y 0) (ht : t ∈ Icc (0:ℝ) 1) : x t ≤ y t := by
  apply sub_nonpos.mp
  refine no_cross (f := fun s => x s-y s) (Trigger.gain_nonneg δ)
    (fun s hs => (a _ hs).sub (b _ hs)) (sub_nonpos.mpr h0) ?_ ht
  intro s hs p
  have e := (rate_lip q hd.1 ha hs σ).dist_le_mul (x s) (y s)
  rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (Trigger.gain_nonneg _),
    abs_of_pos (show 0 < x s-y s from p)] at e
  exact (sub_le_sub (h s hs) (k s hs)).trans ((le_abs_self _).trans e)

end Stability

section Reference

open TransportBound TransportScale TransportTransition TransportPlateau

variable {δ α β σ r t ε η : ℝ} {q : Bool}

theorem target_zero (δ α : ℝ) : target δ α 0 = 0 := by
  rw [target,amplitude_zero,mul_zero,lift_zero]

theorem target_level (b U Q δ : ℝ) (x : X) :
    target δ (level b U Q x) (x 0) = Trigger.path b U Q δ x := by
  rw [target,← amp_level,lift_amp]

theorem target_cont (δ t : ℝ) : Continuous (fun a => target δ a t) :=
  (lift_c1 δ).continuous.comp (continuous_id.mul continuous_const)

theorem target_box (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    target δ α t ∈ Icc (0:ℝ) (1/4) :=
  ⟨(lift_zero δ).symm.trans_le
    ((lift_strict hd.1).monotone (mul_nonneg ha.1 (amplitude_nonneg _))),
    ((lift_strict hd.1).monotone (mul_le_of_le_one_left (amplitude_nonneg _) ha.2)).trans
      (exact_small hd ht)⟩

theorem target_rate (δ : ℝ) (ha : 0 ≤ α) (t : ℝ) :
    HasDerivAt (target δ α) (2*α*speed t*(δ+α*amplitude t)) t := by
  refine ((lift_rate δ _).comp t ((amplitude_rate _).const_mul α)).congr_deriv ?_
  rw [TransportBound.slope,max_eq_left (mul_nonneg ha (amplitude_nonneg _))]
  ring

theorem target_source (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : source δ α t (target δ α t) =
      2*α*speed t*(δ+α*amplitude t) := by
  have g := active_slope hd.1 (show lift δ (α*amplitude t) ≤ 1/4 from
    (target_box hd ha ht).2)
  rw [TransportBound.slope,max_eq_left (mul_nonneg ha.1 (amplitude_nonneg _))] at g
  rw [source,flow,target,
    show Trigger.shape δ (lift δ (α*amplitude t)) = δ+α*amplitude t by linarith only [g]]
  ring

theorem target_deriv (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (target δ α) (source δ α t (target δ α t)) t :=
  (target_rate δ ha.1 _).congr_deriv (target_source hd ha ht).symm

theorem profile_zero (q : Bool) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : profile q δ α 0 t = target δ α t := by
  have a := profile_law q hd ha 0
  have e (s) (hs : s ∈ Icc (0:ℝ) 1) :
      dynamics q δ α 0 s (target δ α s) = source δ α s (target δ α s) := by
    rw [dynamics,add_zero,clip_exact q (source_nonneg hd ha hs _)]
  have d (s) (hs : s ∈ Icc (0:ℝ) 1) := target_deriv hd ha hs
  exact (comparison q hd ha 0 a.rate d (fun _ _ => le_rfl) (fun _ h => (e _ h).le)
    (a.zero.trans (target_zero _ _).symm).le ht).antisymm
    (comparison q hd ha 0 d a.rate (fun _ h => (e _ h).ge) (fun _ _ => le_rfl)
      ((target_zero _ _).trans a.zero.symm).le ht)

theorem profile_order (q : Bool) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (hr : σ ≤ r) (ht : t ∈ Icc (0:ℝ) 1) : profile q δ α σ t ≤ profile q δ α r t := by
  have a := profile_law q hd ha σ
  have b := profile_law q hd ha r
  exact comparison q hd ha σ a.rate b.rate (fun _ _ => le_rfl)
    (fun _ _ => clip_mono q (add_le_add_left hr _)) (a.zero.trans b.zero.symm).le ht

theorem directed_mono (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (σ : ℝ) : MonotoneOn (profile true δ α σ) (Icc (0:ℝ) 1) := by
  have a := profile_law true hd ha σ
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun t ht => (a.rate _ ht).continuousAt.continuousWithinAt)
    (fun t ht => (a.rate _ (interior_subset ht)).hasDerivWithinAt)
    (fun _ _ => le_max_right _ _)

theorem lower_box (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (hr : σ ≤ 0) (ht : t ∈ Icc (0:ℝ) 1) :
    profile true δ α σ t ∈ Icc (0:ℝ) (1/4) :=
  ⟨(profile_law true hd ha σ).zero.symm.trans_le
      (directed_mono hd ha σ (left_mem_Icc.mpr zero_le_one) ht ht.1),
    (profile_order true hd ha hr ht).trans
      ((profile_zero true hd ha ht).trans_le (target_box hd ha ht).2)⟩

theorem lower_wall (δ : ℝ) (hr : σ ≤ 0) (t : ℝ) : profile true δ 0 σ t = 0 := by
  rw [profile,if_pos (And.intro rfl (And.intro rfl hr))]
  rfl

end Reference

section Peak

open TransportBound TransportScale TransportTransition TransportPlateau

variable {δ α β σ r t ε η : ℝ} {q : Bool}

theorem source_order (ha : α ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (δ : ℝ) {x y : ℝ} (h : x ≤ y) (hu : y ≤ 1/4) : source δ α t x ≤ source δ α t y := by
  rw [source,source,flow,flow,add_zero,add_zero,Trigger.shape,Trigger.shape,
    Trigger.cut_active hu,Trigger.cut_active (h.trans hu),mul_one,mul_one]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Trigger.root_mono δ h)
    (mul_nonneg zero_le_two (speed_range ht).1)) ha.1

theorem profile_top (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1) (σ : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) :
    profile false δ α σ t ≤ 9/64+σ*t := by
  have a := profile_law false hd ha σ
  have y := central hd σ
  have k (s) (hs : s ∈ Icc (0:ℝ) 1) :
      dynamics false δ α σ s (center δ σ s) ≤ flow δ σ s (center δ σ s) := by
    have h := mul_nonneg (mul_nonneg zero_le_two (speed_range hs).1)
      (shape_range hd (center δ σ s)).1
    simp only [dynamics,clip,Bool.false_eq_true,if_false,source,flow,add_zero]
    exact add_le_add_right (mul_le_of_le_one_left h ha.2) _
  exact (comparison false hd ha σ a.rate y.rate (fun _ _ => le_rfl) k
    (a.zero.trans y.zero.symm).le ht).trans (center_bound hd σ ht)

theorem time_speed (t : ℝ) : t*(2*speed t) ≤ 1/4 := by
  rw [speed,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg (1-t^2)]

theorem target_bound (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    t * source δ α t (target δ α t) ≤ 3/32 := by
  have k := (mul_le_of_le_one_left (amplitude_nonneg t) ha.2).trans (amplitude_small ht)
  have a : α * (δ+α*amplitude t) ≤ 3/8 :=
    (mul_le_of_le_one_left (add_nonneg hd.1.le (mul_nonneg ha.1 (amplitude_nonneg t)))
      ha.2).trans (by linarith only [hd.2,k])
  have z := mul_nonneg ha.1 (add_nonneg hd.1.le (mul_nonneg ha.1 (amplitude_nonneg t)))
  rw [target_source hd ha ht]
  linarith only [mul_le_mul (time_speed t) a z (by norm_num)]

theorem high_source (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (he : 0 ≤ ε) (ht : t ∈ Icc (0:ℝ) 1) :
    source δ α t (target δ α t) ≤
      dynamics false δ α ε t (profile false δ α ε t) := by
  change _ ≤ source δ α t (profile false δ α ε t) + ε
  rcases le_or_gt (profile false δ α ε t) (1/4) with h|h
  · have g := (profile_zero false hd ha ht).symm.trans_le (profile_order false hd ha he ht)
    exact (source_order ha ht δ g h).trans (le_add_of_nonneg_right he)
  have k := profile_top hd ha ε ht
  have p : 0 < t := by
    by_contra! e
    linarith only [k,h,mul_nonpos_of_nonneg_of_nonpos he e]
  have m : source δ α t (target δ α t) ≤ ε :=
    le_of_mul_le_mul_left (by linarith only [k,h,target_bound hd ha ht]) p
  exact m.trans (le_add_of_nonneg_left (source_nonneg hd ha ht _))

theorem low_source (q : Bool) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (he : 0 ≤ ε) (ht : t ∈ Icc (0:ℝ) 1) :
    dynamics q δ α (-ε) t (profile q δ α (-ε) t) ≤ source δ α t (target δ α t) := by
  have k := (profile_order q hd ha (neg_nonpos.mpr he) ht).trans_eq (profile_zero q hd ha ht)
  have g := source_order ha ht δ k (target_box hd ha ht).2
  exact (clip_mono q ((add_le_of_nonpos_right (neg_nonpos.mpr he)).trans g)).trans_eq
    (clip_exact q (source_nonneg hd ha ht _))

def above (δ ε α t : ℝ) := profile false δ α ε t - target δ α t
def below (q : Bool) (δ ε α t : ℝ) := target δ α t - profile q δ α (-ε) t

theorem high_mono (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (he : 0 ≤ ε) : MonotoneOn (above δ ε α) (Icc (0:ℝ) 1) := by
  have d (s) (hs : s ∈ Icc (0:ℝ) 1) :=
    ((profile_law false hd ha ε).rate s hs).sub (target_deriv hd ha hs)
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun _ hs => (d _ hs).continuousAt.continuousWithinAt)
    (fun _ hs => (d _ (interior_subset hs)).hasDerivWithinAt)
    (fun _ hs => sub_nonneg.mpr (high_source hd ha he (interior_subset hs)))

theorem low_mono (q : Bool) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (he : 0 ≤ ε) : MonotoneOn (below q δ ε α) (Icc (0:ℝ) 1) := by
  have d (s) (hs : s ∈ Icc (0:ℝ) 1) :=
    (target_deriv hd ha hs).sub ((profile_law q hd ha (-ε)).rate s hs)
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun _ hs => (d _ hs).continuousAt.continuousWithinAt)
    (fun _ hs => (d _ (interior_subset hs)).hasDerivWithinAt)
    (fun _ hs => sub_nonneg.mpr (low_source q hd ha he (interior_subset hs)))

end Peak

section Time

open TransportBound TransportScale TransportTransition TransportPlateau

variable {δ α β σ r t ε η : ℝ} {q : Bool}

variable {s : ℝ}

/-- Constant-amplitude comparison with a terminal material line. -/
def matchLevel (α t : ℝ) := 2*α*t^2/(1+t^2)

def denom (t s : ℝ) := 2+(t^2-1)*s^2

def clockMap (t s : ℝ) := s*Real.sqrt (1+t^2)/Real.sqrt (denom t s)

def clockRate (t s : ℝ) := 2*Real.sqrt (1+t^2)/(Real.sqrt (denom t s))^3

theorem match_range (ha : α ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    matchLevel α t ∈ Icc (0:ℝ) 1 := by
  have n := ha.1
  refine ⟨by unfold matchLevel; positivity,?_⟩
  rw [matchLevel,div_le_one (by positivity)]
  linarith only [pow_le_one₀ ht.1 ht.2 (n:=2),mul_le_of_le_one_left (sq_nonneg t) ha.2]

theorem denom_bounds (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    denom t s ∈ Icc (1+t^2) 2 := by
  have k := sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2 (n:=2))
  rw [denom]
  exact ⟨by linarith only [mul_le_of_le_one_right k hs.2,
    mul_le_of_le_one_left (mul_nonneg k hs.1) hs.2],
    by linarith only [mul_nonneg k (sq_nonneg s)]⟩

theorem denom_pos (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    0 < denom t s := lt_of_lt_of_le (by positivity) (denom_bounds ht hs).1

theorem clock_zero (t : ℝ) : clockMap t 0 = 0 := by simp [clockMap]

theorem clock_one (t : ℝ) : clockMap t 1 = 1 := by
  rw [clockMap,show denom t 1 = 1+t^2 by unfold denom; ring,one_mul]
  exact div_self (by positivity)

theorem clock_box (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    clockMap t s ∈ Icc (0:ℝ) 1 := by
  have a := hs.1
  have h := denom_pos ht hs
  exact ⟨by unfold clockMap; positivity,
    (div_le_one (by positivity : 0 < Real.sqrt (denom t s))).mpr
      ((mul_le_of_le_one_left (Real.sqrt_nonneg _) hs.2).trans
        (Real.sqrt_le_sqrt (denom_bounds ht hs).1))⟩

theorem clock_lower (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    t ≤ clockRate t s := by
  have h := denom_pos ht hs
  rw [clockRate,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,← pow_mul,show 3*2 = 2*3 by norm_num,pow_mul,
    Real.sq_sqrt h.le,Real.sq_sqrt (by positivity)]
  have g := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ h.le (denom_bounds ht hs).2 3) (sq_nonneg t)
  linarith only [g,pow_le_one₀ ht.1 ht.2 (n:=2)]

theorem clock_deriv (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    HasDerivAt (clockMap t) (clockRate t s) s := by
  have h := denom_pos ht hs
  have k := (Real.sqrt_pos.2 h).ne'
  have a : HasDerivAt (denom t) ((t^2-1)*(2*s)) s := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub,pow_one,mul_one] using
      ((((hasDerivAt_id' s).pow 2).const_mul (t^2-1)).const_add 2)
  refine (((hasDerivAt_id' s).mul_const (Real.sqrt (1+t^2))).div
    (a.sqrt h.ne') k).congr_deriv ?_
  rw [clockRate]
  field_simp
  rw [pow_succ (Real.sqrt (denom t s)) 2,Real.sq_sqrt h.le,
    show Real.sqrt (1+t^2)*Real.sqrt (denom t s)*(2*Real.sqrt (denom t s)) =
      2*Real.sqrt (1+t^2)*denom t s by
        rw [← Real.sq_sqrt h.le]
        rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
        ring]
  unfold denom
  ring

end Time

section Matching

open TransportBound TransportScale TransportTransition TransportPlateau

variable {δ α β σ r t ε η : ℝ} {q : Bool}

variable {s : ℝ}

theorem time_label (α : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    α * amplitude (t*s) = matchLevel α t * amplitude (clockMap t s) := by
  have h := denom_pos ht hs
  rw [matchLevel,amplitude,amplitude,clockMap,div_pow,mul_pow s,
    Real.sq_sqrt (by positivity),Real.sq_sqrt h.le]
  field_simp
  unfold denom
  ring

theorem same_target (δ α : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    target δ α t = target δ (matchLevel α t) 1 := by
  have g := time_label α ht end_time
  rw [clock_one,mul_one] at g
  rw [target,target,g]

theorem time_speed_match (α : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    α*speed (t*s)*t = matchLevel α t * speed (clockMap t s) * clockRate t s := by
  have a : HasDerivAt (fun u => α*amplitude (t*u)) (α*speed (t*s)*t) s := by
    simpa only [mul_one] using (((amplitude_rate _).const_mul α).comp s
      ((hasDerivAt_id' s).const_mul t))
  have b := ((amplitude_rate _).const_mul (matchLevel α t)).comp s (clock_deriv ht hs)
  have d := uniqueDiffOn_Icc (show (0:ℝ) < 1 from zero_lt_one) s hs
  exact (a.hasDerivWithinAt.derivWithin d).symm.trans
    ((b.hasDerivWithinAt.congr (fun _ h => time_label α ht h)
      (time_label α ht hs)).derivWithin d)

theorem time_source (δ α x : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    source δ α (t*s) x*t =
      source δ (matchLevel α t) (clockMap t s) x*clockRate t s := by
  rw [source,source,flow,flow]
  linarith only [congrArg (fun z => z * Trigger.shape δ x) (time_speed_match α ht hs)]

theorem time_upper (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (he : 0 ≤ ε) (ht : t ∈ Icc (0:ℝ) 1) :
    profile false δ α ε t ≤ profile false δ (matchLevel α t) ε 1 := by
  let F := profile false δ α ε
  let G := profile false δ (matchLevel α t) ε
  have a := profile_law false hd ha ε
  have b := profile_law false hd (match_range ha ht) ε
  have i (s) (hs : s ∈ Icc (0:ℝ) 1) : t*s ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg ht.1 hs.1,(mul_le_of_le_one_right ht.1 hs.2).trans ht.2⟩
  have k : F (t*1) - G (clockMap t 1) ≤ 0 := by
    refine no_cross (f:=fun s => F (t*s) - G (clockMap t s)) (Trigger.gain_nonneg δ)
      (fun s hs => ((a.rate _ (i s hs)).comp s ((hasDerivAt_id' s).const_mul t)).sub
        ((b.rate _ (clock_box ht hs)).comp s (clock_deriv ht hs)))
      (by simp [F,G,a.zero,b.zero,clock_zero]) ?_ end_time
    intro s hs u
    change 0 < F (t*s) - G (clockMap t s) at u
    have m := (le_abs_self _).trans (drift hd.1 ha (i s hs) (F (t*s)) (G (clockMap t s)))
    rw [abs_of_pos u] at m
    have n := (mul_le_mul_of_nonneg_right m ht.1).trans
      (mul_le_of_le_one_right (mul_nonneg (Trigger.gain_nonneg δ) u.le) ht.2)
    change (source δ α (t*s) (F (t*s)) + ε)*(t*1) -
      (source δ (matchLevel α t) (clockMap t s) (G (clockMap t s)) + ε)*clockRate t s ≤
      Trigger.gain δ * (F (t*s)-G (clockMap t s))
    linarith only [n,time_source δ α (G (clockMap t s)) ht hs,
      mul_le_mul_of_nonneg_left (clock_lower ht hs) he]
  rw [mul_one,clock_one] at k
  exact sub_nonpos.mp k

end Matching

section Maximum

open TransportBound TransportScale TransportTransition TransportPlateau

variable {δ α β σ r t ε η : ℝ} {q : Bool}

/-- At each material label the upper endpoint for the forward class
is the signed endpoint truncated at the physical test-field cap. -/
def top (q : Bool) (δ ε α : ℝ) :=
  if q then min (1/4) (profile false δ α ε 1) else profile false δ α ε 1

def bottom (q : Bool) (δ ε α : ℝ) := profile q δ α (-ε) 1

def deviation (q : Bool) (δ ε α : ℝ) :=
  max (top q δ ε α-target δ α 1) (target δ α 1-bottom q δ ε α)

def radius (q : Bool) (δ ε : ℝ) :=
  sSup (deviation q δ ε '' Icc (0:ℝ) 1)

theorem top_cont (q : Bool) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ε : ℝ) :
    ContinuousOn (top q δ ε) (Icc (0:ℝ) 1) := by
  cases q
  · exact profile_cont false hd ε end_time
  exact continuousOn_const.inf (profile_cont false hd ε end_time)

theorem top_tol (q : Bool) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1) :
    Continuous (fun e => top q δ e α) := by
  cases q
  · exact parameter_cont false hd ha end_time
  exact continuous_const.min (parameter_cont false hd ha end_time)

theorem bottom_tol (q : Bool) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1) :
    Continuous (fun e => bottom q δ e α) :=
  (parameter_cont q hd ha end_time).comp continuous_id.neg

theorem deviation_cont (q : Bool) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ε : ℝ) :
    ContinuousOn (deviation q δ ε) (Icc (0:ℝ) 1) :=
  ((top_cont q hd ε).sub (target_cont δ 1).continuousOn).sup
    ((target_cont δ 1).continuousOn.sub (profile_cont q hd (-ε) end_time))

theorem radius_max (q : Bool) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ε : ℝ) :
    IsGreatest (deviation q δ ε '' Icc (0:ℝ) 1) (radius q δ ε) := by
  obtain ⟨x,hx,m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (deviation_cont q hd ε)
  have k : IsGreatest (deviation q δ ε '' Icc (0:ℝ) 1) (deviation q δ ε x) := by
    refine ⟨mem_image_of_mem _ hx,?_⟩
    rintro _ ⟨a,ha,rfl⟩
    exact m ha
  rw [radius,k.csSup_eq]
  exact k

theorem radius_iff (q : Bool) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ε R : ℝ) :
    radius q δ ε ≤ R ↔ ∀ a ∈ Icc (0:ℝ) 1, deviation q δ ε a ≤ R := by
  have m := radius_max q hd ε
  refine ⟨fun h _ ha => (m.2 (mem_image_of_mem _ ha)).trans h,fun h => ?_⟩
  obtain ⟨a,ha,e⟩ := m.1
  exact e.symm.trans_le (h _ ha)

theorem bottom_le (q : Bool) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (he : 0 ≤ ε) : bottom q δ ε α ≤ target δ α 1 :=
  (profile_order q hd ha (neg_nonpos.mpr he) end_time).trans_eq (profile_zero q hd ha end_time)

theorem le_top (q : Bool) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (he : 0 ≤ ε) : target δ α 1 ≤ top q δ ε α := by
  have k := (profile_zero false hd ha end_time).symm.trans_le
    (profile_order false hd ha he end_time)
  cases q
  · exact k
  exact le_min (target_box hd ha end_time).2 k

theorem radius_zero (q : Bool) (hd : δ ∈ Ioc (0:ℝ) (1/4)) :
    radius q δ 0 = 0 := by
  obtain ⟨α,ha,e⟩ := (radius_max q hd 0).1
  have h : top q δ 0 α = target δ α 1 := by
    cases q
    · exact profile_zero false hd ha end_time
    change min (1/4) (profile false δ α 0 1) = _
    rw [profile_zero false hd ha end_time,min_eq_right (target_box hd ha end_time).2]
  rw [← e,deviation,h,bottom,neg_zero,profile_zero q hd ha end_time,sub_self,max_self]

end Maximum

section TubeUpper

open TransportBound TransportScale TransportTransition TransportPlateau

variable {δ α β σ r t ε η : ℝ} {q : Bool}

variable {a v y f : ℝ → ℝ} {R : ℝ}
variable (p : TransportScale.Path δ α ε a v y f)
include p

theorem normalized_rate (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt y (source δ α t (y t)+f t) t := by
  refine (p.flow _ ht).congr_deriv ?_
  rw [line_speed p ht,source,flow]
  ring

theorem profile_upper (ht : t ∈ Icc (0:ℝ) 1) :
    y t ≤ profile false δ α ε t := by
  have m := profile_law false p.reg p.level ε
  exact comparison false p.reg p.level ε (fun _ hs => normalized_rate p hs) m.rate
    (fun _ hs => add_le_add_left (abs_le.mp (p.bound _ hs)).2 _)
    (fun _ _ => le_rfl) (p.zero.trans m.zero.symm).le ht

theorem profile_lower (q : Bool)
    (h : q = true → ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ source δ α s (y s)+f s)
    (ht : t ∈ Icc (0:ℝ) 1) : profile q δ α (-ε) t ≤ y t := by
  have m := profile_law q p.reg p.level (-ε)
  refine comparison q p.reg p.level (-ε) m.rate (fun _ hs => normalized_rate p hs)
    (fun _ _ => le_rfl) ?_ (m.zero.trans p.zero.symm).le ht
  intro s hs
  have k := add_le_add_left (abs_le.mp (p.bound _ hs)).1 (source δ α s (y s))
  cases q
  · exact k
  exact max_le k (h rfl _ hs)

theorem tube_bound (q : Bool)
    (h : q = true → ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ source δ α s (y s)+f s)
    (ht : t ∈ Icc (0:ℝ) 1) (hc : q = true → y t ≤ 1/4) (hr : radius q δ ε ≤ R) :
    |y t - lift δ (a t)| ≤ R := by
  have m := (radius_iff q p.reg ε R).mp hr
  have l := profile_lower p q h ht
  have u := profile_upper p ht
  have b := p.level
  have e := p.error_nonneg
  rw [p.amp]
  apply abs_sub_le_iff.mpr
  constructor
  · cases q
    · exact (sub_le_sub_right u _).trans
        ((high_mono p.reg b e ht end_time ht.2).trans (max_le_iff.mp (m _ b)).1)
    have g := time_upper p.reg b e ht
    have k : y t ≤ top true δ ε (matchLevel α t) := le_min (hc rfl) (u.trans g)
    change y t - target δ α t ≤ R
    rw [same_target δ α ht]
    exact (sub_le_sub_right k _).trans (max_le_iff.mp (m _ (match_range b ht))).1
  exact (sub_le_sub_left l _).trans
    ((low_mono q p.reg b e ht end_time ht.2).trans (max_le_iff.mp (m _ b)).2)

end TubeUpper

section RowsUpper

open TransportBound TransportScale TransportTransition TransportPlateau

variable {δ α β σ r t ε η : ℝ} {q : Bool}

open MeasureTheory

variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I] [DecidableEq I]
  {p : Flow C E I} {l h : I} {w : Scalar}
  {b U Q R : ℝ} {x : X}

def uniform (q : Bool) (p : Flow C E I) (l h : I) (b U Q δ ε R : ℝ) : Prop :=
  if q then Constrained p l h b U Q δ ε R else Control p l h b U Q δ ε R

theorem upper_rows (q : Bool) (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (hr : radius q δ ε ≤ R) :
    uniform q p l h b U Q δ ε R := by
  cases q
  · exact controls d hp hz hd (fun a _ _ ht =>
      tube_bound a false (by simp) ht (by simp) hr)
  change Constrained p l h b U Q δ ε R
  intro w hw e
  have g := (tube_rows d hp hw.smooth _ (input_cont _ _ _ _ hw.smooth.continuous) hz).mp e
  filter_upwards [ae_restrict_mem (Trigger.tube_closed b U Q).measurableSet] with x hx
  have k := line_path b U Q hd hw.smooth (hw.zero _ (arc_time _ _ x 0))
    (fun _ hs => g _ (TransportLimit.inside hx hs))
  have a (s) (hs : s ∈ Icc (0:ℝ) 1) :=
    (hw.inc _ (TransportLimit.inside hx hs)).trans_eq
      ((normalized_rate k hs).unique (arc_value b U hw.smooth x s)).symm
  have m := tube_bound k true (fun _ => a) hx.1
    (fun _ => by rw [Function.comp_apply,arc_here]; exact (hw.range _ hx).2) hr
  simpa only [Function.comp_apply,arc_here,lift_amp] using m

omit [Fintype C] in
theorem row_point (hr : uniform q p l h b U Q δ ε R)
    (hw : ContDiff ℝ 1 w)
    (hi : ∀ x : X, x 0 = 0 → w x = 0) (hg : q = true → Forward b U Q w)
    (he : admissible p l h b U Q δ ε w) (hx : x ∈ Trigger.tube b U Q) :
    |w x - Trigger.path b U Q δ x| ≤ R := by
  have a : ∀ᵐ z ∂volume.restrict (Trigger.tube b U Q), |w z-Trigger.path b U Q δ z| ≤ R := by
    cases q
    · exact (show Control p l h b U Q δ ε R from hr) w hw (fun x _ => hi x) he
    exact (show Constrained p l h b U Q δ ε R from hr) w (hg rfl) he
  have c := (hw.continuous.sub (Trigger.path_c1 b U Q δ).continuous).abs
  exact (Trigger.tube_ae b U Q c R).mp a _ hx

theorem nonnegative (q : Bool) (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) (hr : uniform q p l h b U Q δ ε R) :
    0 ≤ R := by
  have g : Constrained p l h b U Q δ ε R := by
    cases q
    · exact restrict hr
    exact hr
  have k := (terminal_forward hd he)
  rw [← forward_interval d hp hz hd he] at k
  exact (abs_nonneg _).trans (forward_member g k)

end RowsUpper

section Labels

open TransportBound TransportScale TransportTransition TransportPlateau

variable {δ α β σ r t ε η : ℝ} {q : Bool}

theorem terminal_label (b U Q : ℝ) (ha : α ∈ Icc (0:ℝ) 1) :
    ∃ x ∈ Trigger.tube b U Q, x 0 = 1 ∧ level b U Q x = α := by
  have g : α ∈ Icc (Trigger.gate 1) (Trigger.gate 0) := by
    simpa [Trigger.gate] using ha
  obtain ⟨r,hr,e⟩ := intermediate_value_Icc' zero_le_one
    Trigger.gate_c1.continuous.continuousOn g
  let x : X := ![1,U-Q,0,r]
  have k : Trigger.label b U Q x = ![0,0,r] := by
    funext i
    fin_cases i <;> simp [Trigger.label,x]
  refine ⟨x,⟨end_time,?_⟩,rfl,?_⟩
  · intro i
    rw [k]
    fin_cases i <;> simp [abs_of_nonneg hr.1,hr.2]
  rw [level,Trigger.beta,k,Fin.prod_univ_three]
  have q : Trigger.gate 0 = 1 := by norm_num [Trigger.gate]
  simp [q,e]

end Labels

section Cover

open TransportBound TransportScale TransportTransition TransportPlateau

variable {δ α β σ r t ε η : ℝ} {q : Bool}

variable {H : ℝ}

abbrev Label := Icc (0:ℝ) 1

/-- A mask which isolates a specific interpolation point. -/
def mask (b z a : ℝ) := if z = b then 1 else (a-b)^2

def bump (H b : ℝ) (z : Label) (a : ℝ) :=
  Evolve.start (H^2-(a-z.val)^2) * mask 0 z a * mask b z a

theorem mask_c1 (b z : ℝ) : ContDiff ℝ 1 (mask b z) := by
  by_cases h : z = b
  · rw [show mask b z = fun _ => 1 from funext fun _ => if_pos h]
    exact contDiff_const
  have k : mask b z = fun a => (a-b)^2 := funext fun _ => if_neg h
  rw [k]
  exact (contDiff_id.sub contDiff_const).pow _

theorem mask_sign (b z a : ℝ) : 0 ≤ mask b z a := by
  rw [mask]
  split
  · exact zero_le_one
  exact sq_nonneg _

theorem mask_pos (b z : ℝ) : 0 < mask b z z := by
  rw [mask]
  split
  · exact zero_lt_one
  next h => exact sq_pos_of_ne_zero (sub_ne_zero.mpr h)

theorem bump_c1 (H b : ℝ) (z : Label) : ContDiff ℝ 1 (bump H b z) :=
  ((Evolve.start_smooth.comp (contDiff_const.sub
    ((contDiff_id.sub contDiff_const).pow 2))).mul (mask_c1 0 z)).mul (mask_c1 b z)

theorem bump_self (h : 0 < H) (b : ℝ) (z : Label) : 0 < bump H b z z := by
  rw [bump,Evolve.start,sub_self,zero_pow (by decide : 2 ≠ 0),sub_zero,
    max_eq_left (sq_nonneg _)]
  exact mul_pos (mul_pos (by positivity) (mask_pos 0 _)) (mask_pos b _)

theorem bump_sign (H b a : ℝ) (z : Label) : 0 ≤ bump H b z a :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (mask_sign _ _ _)) (mask_sign _ _ _)

theorem supported (h : 0 < H) {a b : ℝ} {z : Label} (k : 0 < bump H b z a) :
    |a-z.val| ≤ H ∧ (a = b → z.val = b) ∧ (a = 0 → z.val = 0) := by
  refine ⟨?_,?_,?_⟩
  · by_contra! u
    have m : H^2-(a-z.val)^2 ≤ 0 := by
      have q := pow_le_pow_left₀ h.le u.le 2
      rw [sq_abs] at q
      exact sub_nonpos.mpr q
    simp [bump,Evolve.start,max_eq_right m] at k
  · rintro rfl
    by_contra u
    simp [bump,mask,u] at k
  rintro rfl
  by_contra u
  simp [bump,mask,u] at k

/-- A finite family of smooth compactly supported coefficients whose
sum is positive on [0,1]. Its normalization interpolates at b and 0. -/
structure Mesh (H b : ℝ) where
  nodes : Finset Label
  width : 0 < H
  covers : ∀ a ∈ Icc (0:ℝ) 1, 0 < ∑ z ∈ nodes, bump H b z a

theorem exists_mesh (h : 0 < H) (b : ℝ) : Nonempty (Mesh H b) := by
  let U := fun z : Label => {a : ℝ | 0 < bump H b z a}
  have o (z) : IsOpen (U z) := isOpen_lt continuous_const (bump_c1 H b z).continuous
  have s : Icc (0:ℝ) 1 ⊆ ⋃ z, U z := fun a ha => mem_iUnion.mpr
    ⟨⟨a,ha⟩,bump_self h b ⟨a,ha⟩⟩
  obtain ⟨N,e⟩ := isCompact_Icc.elim_finite_subcover U o s
  refine ⟨⟨N,h,?_⟩⟩
  intro a ha
  obtain ⟨z,hz,k⟩ := mem_iUnion₂.mp (e ha)
  exact Finset.sum_pos' (fun _ _ => bump_sign _ _ _ _) ⟨z,hz,k⟩

end Cover

section Average

open TransportBound TransportScale TransportTransition TransportPlateau

variable {δ α β σ r t ε η : ℝ} {q : Bool}

variable {H : ℝ}

namespace Mesh

variable (M : Mesh H β)

def coeff (a : ℝ) (z : Label) := bump H β z a / ∑ i ∈ M.nodes, bump H β i a

def mean (a : ℝ) (f : Label → ℝ) := ∑ z ∈ M.nodes, M.coeff a z * f z

theorem coeff_c1 (b U Q : ℝ) (z : Label) :
    ContDiff ℝ 1 (fun x => M.coeff (level b U Q x) z) := by
  have m : ContDiff ℝ 1 (level b U Q) := contDiff_const.mul (Trigger.beta_c1 b U Q)
  exact ((bump_c1 H β z).comp m).div
    (ContDiff.sum (fun i _ => (bump_c1 H β i).comp m))
    (fun x => (M.covers _ (level_range b U Q x)).ne')

theorem positive (ha : α ∈ Icc (0:ℝ) 1) (z : Label) : 0 ≤ M.coeff α z :=
  div_nonneg (bump_sign _ _ _ _) (M.covers _ ha).le

theorem unit (ha : α ∈ Icc (0:ℝ) 1) : ∑ z ∈ M.nodes, M.coeff α z = 1 := by
  simp only [coeff,← Finset.sum_div]
  exact div_self (M.covers _ ha).ne'

theorem localize (ha : α ∈ Icc (0:ℝ) 1) {z : Label} (h : 0 < M.coeff α z) :
    |α-z.val| ≤ H ∧ (α = β → z.val = β) ∧ (α = 0 → z.val = 0) :=
  supported M.width (by
    have k := (lt_div_iff₀ (M.covers _ ha)).mp h
    rwa [zero_mul] at k)

theorem constant (ha : α ∈ Icc (0:ℝ) 1) (c : ℝ) : M.mean α (fun _ => c) = c := by
  rw [mean,← Finset.sum_mul,M.unit ha,one_mul]

theorem le_mean (ha : α ∈ Icc (0:ℝ) 1) {f : Label → ℝ} {c : ℝ}
    (h : ∀ i, 0 < M.coeff α i → c ≤ f i) : c ≤ M.mean α f := by
  apply le_trans (M.constant ha c).symm.le
  apply Finset.sum_le_sum
  intro i _
  rcases (M.positive ha i).eq_or_lt with k|k
  · simp [← k]
  exact mul_le_mul_of_nonneg_left (h i k) k.le

theorem mean_le (ha : α ∈ Icc (0:ℝ) 1) {f : Label → ℝ} {c : ℝ}
    (h : ∀ i, 0 < M.coeff α i → f i ≤ c) : M.mean α f ≤ c := by
  apply le_trans _ (M.constant ha c).le
  apply Finset.sum_le_sum
  intro i _
  rcases (M.positive ha i).eq_or_lt with k|k
  · simp [← k]
  exact mul_le_mul_of_nonneg_left (h i k) k.le

theorem mean_error (ha : α ∈ Icc (0:ℝ) 1) {f : Label → ℝ} {c e : ℝ}
    (h : ∀ i, 0 < M.coeff α i → |f i-c| ≤ e) : |M.mean α f-c| ≤ e := by
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add]
  exact ⟨M.le_mean ha (fun i k => le_sub_iff_add_le.mp (abs_le.mp (h i k)).1),
    M.mean_le ha (fun i k => sub_le_iff_le_add.mp (abs_le.mp (h i k)).2)⟩

theorem mean_eq (ha : α ∈ Icc (0:ℝ) 1) {f : Label → ℝ} {c : ℝ}
    (h : ∀ i, 0 < M.coeff α i → f i = c) : M.mean α f = c :=
  (M.mean_le ha (fun i k => (h i k).le)).antisymm
    (M.le_mean ha (fun i k => (h i k).ge))

theorem interpolate (hb : β ∈ Icc (0:ℝ) 1) (f : ℝ → ℝ) :
    M.mean β (fun i => f i.val) = f β :=
  M.mean_eq hb (fun _ k => congrArg f ((M.localize hb k).2.1 rfl))

theorem wall (f : ℝ → ℝ) : M.mean 0 (fun i => f i.val) = f 0 := by
  have h : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  exact M.mean_eq h (fun i k => congrArg f ((M.localize h k).2.2 rfl))

end Mesh

end Average

section Sheet

open TransportBound TransportScale TransportTransition TransportPlateau

variable {δ α β σ r t ε η : ℝ} {q : Bool}

variable {H : ℝ}

variable {b U Q L : ℝ} {x : X} {u : ℝ → ℝ}

/-- A family of scalar controlled solutions, to be interpolated in
the label. Only the control has a prescribed Lipschitz constant. -/
structure Family (q : Bool) (δ η L : ℝ) (u : ℝ → ℝ) : Prop where
  reg : δ ∈ Ioc (0:ℝ) (1/4)
  nonneg : 0 ≤ L
  tol : ∀ a ∈ Icc (0:ℝ) 1, |u a| ≤ η
  lip : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, |u a-u b| ≤ L * |a-b|
  wall : q = true → u 0 ≤ 0
  box : q = true → ∀ a ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
    profile q δ a (u a) t ∈ Icc (0:ℝ) (1/4)

def sample (q : Bool) (δ : ℝ) (u : ℝ → ℝ) (a t : ℝ) := profile q δ a (u a) t

def sampleRate (q : Bool) (δ : ℝ) (u : ℝ → ℝ) (a t : ℝ) :=
  dynamics q δ a (u a) t (sample q δ u a t)

def modulus (δ L : ℝ) := growth δ * (1+L)

theorem modulus_nonneg (δ : ℝ) (h : 0 ≤ L) : 0 ≤ modulus δ L :=
  mul_nonneg (growth_pos _).le (add_nonneg zero_le_one h)

theorem sample_lip (g : Family q δ η L u) (ha : α ∈ Icc (0:ℝ) 1)
    (hb : β ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    |sample q δ u α t-sample q δ u β t| ≤ modulus δ L * |α-β| := by
  refine le_trans (stability q g.reg ha hb (u α) (u β) ht) ?_
  rw [modulus,mul_assoc,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_left (g.lip _ ha _ hb) _) (growth_pos _).le

theorem sample_error (g : Family q δ η L u) (ha : α ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    |sampleRate q δ u α t-source δ α t (sample q δ u α t)| ≤ η := by
  have k := clip_short q (source δ α t (sample q δ u α t)+u α)
    (source δ α t (sample q δ u α t))
  rw [clip_exact q (source_nonneg g.reg ha ht _),add_sub_cancel_left] at k
  exact k.trans (g.tol _ ha)

namespace Mesh

variable (M : Mesh H β)

def sheet (q : Bool) (δ : ℝ) (u : ℝ → ℝ) (α t : ℝ) :=
  M.mean α (fun i => sample q δ u i t)

def rate (q : Bool) (δ : ℝ) (u : ℝ → ℝ) (α t : ℝ) :=
  M.mean α (fun i => sampleRate q δ u i t)

def field (q : Bool) (b U Q δ : ℝ) (u : ℝ → ℝ) (x : X) :=
  M.sheet q δ u (level b U Q x) (x 0)

theorem sheet_zero (g : Family q δ η L u) (ha : α ∈ Icc (0:ℝ) 1) :
    M.sheet q δ u α 0 = 0 :=
  M.mean_eq ha (fun i _ => (profile_law q g.reg i.property _).zero)

theorem sheet_at (hb : β ∈ Icc (0:ℝ) 1) (q : Bool) (δ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    M.sheet q δ u β t = profile q δ β (u β) t :=
  M.interpolate hb (fun a => sample q δ u a t)

theorem sheet_wall (g : Family true δ η L u) (t : ℝ) :
    M.sheet true δ u 0 t = 0 :=
  (M.wall (fun a => sample true δ u a t)).trans (lower_wall δ (g.wall rfl) t)

theorem sheet_box (g : Family true δ η L u) (ha : α ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    M.sheet true δ u α t ∈ Icc (0:ℝ) (1/4) :=
  ⟨M.le_mean ha (fun i _ => (g.box rfl _ i.property _ ht).1),
    M.mean_le ha (fun i _ => (g.box rfl _ i.property _ ht).2)⟩

theorem rate_nonneg (ha : α ∈ Icc (0:ℝ) 1) (δ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    0 ≤ M.rate true δ u α t :=
  M.le_mean ha (fun _ _ => le_max_right _ _)

theorem sheet_deriv (g : Family q δ η L u) (α : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (M.sheet q δ u α) (M.rate q δ u α t) t :=
  HasDerivAt.sum (A:=fun i s => M.coeff α i * sample q δ u i s)
    (A':=fun i => M.coeff α i * sampleRate q δ u i t)
    (fun i _ => ((profile_law q g.reg i.property (u i)).rate _ ht).const_mul _)

theorem field_c1 (b U Q : ℝ) (g : Family q δ η L u) :
    ContDiff ℝ 1 (M.field q b U Q δ u) := by
  have k (i : Label) : ContDiff ℝ 1 (fun x : X => sample q δ u i (x 0)) :=
    (profile_law q g.reg i.property (u i)).smooth.comp (contDiff_apply ℝ ℝ (0:Slot))
  exact ContDiff.sum (f:=fun i x => M.coeff (level b U Q x) i * sample q δ u i (x 0))
    (fun i _ => (M.coeff_c1 b U Q i).mul (k i))

theorem field_zero (b U Q : ℝ) (g : Family q δ η L u) (hx : x 0 = 0) :
    M.field q b U Q δ u x = 0 := by
  rw [field,hx,M.sheet_zero g (level_range b U Q x)]

theorem field_rate (b U Q : ℝ) (g : Family q δ η L u)
    (hx : x 0 ∈ Icc (0:ℝ) 1) :
    Carrier.rate b U (M.field q b U Q δ u) x = M.rate q δ u (level b U Q x) (x 0) := by
  have k := arc_value b U (M.field_c1 b U Q g) x (x 0)
  have e : M.field q b U Q δ u ∘ arc b U x = M.sheet q δ u (level b U Q x) := by
    funext t
    rw [Function.comp_apply,field,arc_time,level,arc,Trigger.beta_along]
    rfl
  rw [e,arc_here] at k
  exact k.unique (M.sheet_deriv g _ hx)

theorem field_forward (b U Q : ℝ) (g : Family true δ η L u) :
    Forward b U Q (M.field true b U Q δ u) := by
  refine ⟨M.field_c1 _ _ _ g,fun _ => M.field_zero b U Q g,?_,
    fun _ hx => M.sheet_box g (level_range _ _ _ _) hx.1,?_⟩
  · intro z hz
    rw [field,level,Trigger.beta_wall _ _ _ hz,mul_zero,M.sheet_wall g]
  intro z hz
  rw [M.field_rate b U Q g hz.1]
  exact M.rate_nonneg (level_range _ _ _ _) _ _ _

end Mesh

end Sheet

section SheetRows

open TransportBound TransportScale TransportTransition TransportPlateau

variable {δ α β σ r t ε η : ℝ} {q : Bool}

variable {H : ℝ}

variable {b U Q L : ℝ} {x : X} {u : ℝ → ℝ}

def cost (δ L : ℝ) := 1 + 2 * Trigger.gain δ * modulus δ L

theorem cost_pos (δ : ℝ) (hl : 0 ≤ L) : 0 < cost δ L :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg
    (mul_nonneg zero_le_two (Trigger.gain_nonneg _)) (modulus_nonneg δ hl))

namespace Mesh

variable (M : Mesh H β)

theorem sheet_error (g : Family q δ η L u) (ha : α ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    |M.sheet q δ u α t - sample q δ u α t| ≤ modulus δ L * H := by
  apply M.mean_error ha
  intro i k
  rw [abs_sub_comm]
  exact (sample_lip g ha i.property ht).trans
    (mul_le_mul_of_nonneg_left (M.localize ha k).1 (modulus_nonneg δ g.nonneg))

theorem rate_error (g : Family q δ η L u) (ha : α ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    |M.rate q δ u α t - source δ α t (M.sheet q δ u α t)| ≤ η + cost δ L * H := by
  apply M.mean_error ha
  intro i k
  have a := (M.localize ha k).1
  have b := (sample_lip g ha i.property ht).trans
    (mul_le_mul_of_nonneg_left a (modulus_nonneg δ g.nonneg))
  have m := (abs_sub_le (M.sheet q δ u α t) (sample q δ u α t)
    (sample q δ u i t)).trans (add_le_add (M.sheet_error g ha ht) b)
  apply le_trans (abs_sub_le _ (source δ i t (sample q δ u i t)) _)
  apply add_le_add (sample_error g i.property ht)
  rw [abs_sub_comm]
  apply le_trans (source_diff g.reg ha ht _ _ _)
  rw [cost]
  linarith only [a,mul_le_mul_of_nonneg_left m (Trigger.gain_nonneg δ)]

theorem residual (b U Q : ℝ) (g : Family q δ η L u) (hx : x 0 ∈ Icc (0:ℝ) 1) :
    |defect b U Q δ (M.field q b U Q δ u) x| ≤ η + cost δ L * H := by
  have h := M.rate_error g (level_range b U Q x) hx
  rw [TransportBound.defect,Pi.sub_apply,M.field_rate b U Q g hx,input_eq,speed_level,
    field]
  rw [source,flow,add_zero] at h
  convert h using 3
  ring

end Mesh

variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I] [DecidableEq I]
  {p : Flow C E I} {l h : I} {R : ℝ}

/-- The interpolated fields meet the original cell residuals at
tolerance ε. There is no loss of accuracy at the selected label. -/
theorem realize (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (g : Family q δ η L u) (he : η < ε) (hb : β ∈ Icc (0:ℝ) 1) :
    ∃ w : Scalar, ContDiff ℝ 1 w ∧ (∀ x : X, x 0 = 0 → w x = 0) ∧
      (q = true → Forward b U Q w) ∧ admissible p l h b U Q δ ε w ∧
      ∀ x : X, level b U Q x = β → w x = profile q δ β (u β) (x 0) := by
  have k := cost_pos δ g.nonneg
  have w := div_pos (sub_pos.mpr he) k
  obtain ⟨M⟩ := exists_mesh w β
  have hc := M.field_c1 b U Q g
  refine ⟨M.field q b U Q δ u,hc,fun _ => M.field_zero b U Q g,?_,?_,?_⟩
  · rintro rfl
    exact M.field_forward b U Q g
  · apply (tube_rows d hp hc _ (input_cont b U Q δ hc.continuous) hz).mpr
    intro z h
    refine (M.residual b U Q g h.1).trans_eq ?_
    rw [mul_div_cancel₀ _ k.ne',add_sub_cancel]
  intro z h
  rw [Mesh.field,h,M.sheet_at hb]

theorem family_test (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (g : Family q δ η L u) (he : η < ε) (hb : β ∈ Icc (0:ℝ) 1)
    (hr : uniform q p l h b U Q δ ε R) :
    |profile q δ β (u β) 1 - target δ β 1| ≤ R := by
  obtain ⟨w,hw,hi,hg,e,v⟩ := realize d hp hz g he hb
  obtain ⟨z,hz,ht,hb⟩ := terminal_label b U Q hb
  have k := row_point hr hw hi hg e hz
  rwa [v _ hb,← target_level,hb,ht] at k

end SheetRows

section Families

open TransportBound TransportScale TransportTransition TransportPlateau

variable {δ α β σ r t ε η : ℝ} {q : Bool}

variable {H : ℝ}

variable {b U Q L : ℝ} {x : X} {u : ℝ → ℝ}

theorem bottom_family (q : Bool) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ η) :
    Family q δ η 0 (fun _ => -η) := by
  refine ⟨hd,le_rfl,by simp [abs_of_nonneg he],by simp,fun _ => neg_nonpos.mpr he,?_⟩
  rintro rfl _ ha _ ht
  exact lower_box hd ha (neg_nonpos.mpr he) ht

theorem top_family (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ η) :
    Family false δ η 0 (fun _ => η) :=
  ⟨hd,le_rfl,by simp [abs_of_nonneg he],by simp,by simp,by simp⟩

theorem positive_identity (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (h : 0 ≤ σ) (ht : t ∈ Icc (0:ℝ) 1) :
    profile true δ α σ t = profile false δ α σ t := by
  have g (s) (hs : s ∈ Icc (0:ℝ) 1) (y : ℝ) :
      dynamics true δ α σ s y = dynamics false δ α σ s y :=
    clip_exact true (add_nonneg (source_nonneg hd ha hs y) h)
  have a := profile_law true hd ha σ
  have b := profile_law false hd ha σ
  exact (comparison false hd ha σ a.rate b.rate (fun _ hs => (g _ hs _).le)
    (fun _ _ => le_rfl) (a.zero.trans b.zero.symm).le ht).antisymm
      (comparison false hd ha σ b.rate a.rate (fun _ _ => le_rfl)
        (fun _ hs => (g _ hs _).ge) (b.zero.trans a.zero.symm).le ht)

theorem clipped_value (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1) (he : 0 ≤ η) :
    ∃ σ ∈ Icc (0:ℝ) η, profile true δ α σ 1 = top true δ η α := by
  have f : top true δ η α ∈ Icc (profile true δ α 0 1) (profile true δ α η 1) :=
    ⟨(profile_zero true hd ha end_time).trans_le (le_top true hd ha he),
      (min_le_right _ _).trans_eq (positive_identity hd ha he end_time).symm⟩
  exact intermediate_value_Icc he (parameter_cont true hd ha end_time).continuousOn f

def taper (β σ L a : ℝ) := max (σ - L*|a-β|) 0

theorem taper_center (β σ L : ℝ) (h : 0 ≤ σ) : taper β σ L β = σ := by
  rw [taper,sub_self,abs_zero,mul_zero,sub_zero,max_eq_left h]

theorem taper_lip (β σ : ℝ) (hl : 0 ≤ L) (a b : ℝ) :
    |taper β σ L a - taper β σ L b| ≤ L*|a-b| := by
  apply le_trans (abs_max_sub_max_le_abs _ _ _)
  rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_nonneg hl]
  apply mul_le_mul_of_nonneg_left _ hl
  exact (abs_abs_sub_abs_le _ _).trans_eq (by rw [sub_sub_sub_cancel_right,abs_sub_comm])

theorem taper_order (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (hb : β ∈ Icc (0:ℝ) 1) (hl : 1 ≤ L) (σ : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) (h : 0 < taper β σ L α) :
    profile true δ α (taper β σ L α) t ≤ profile true δ β σ t := by
  have a := profile_law true hd ha (taper β σ L α)
  have b := profile_law true hd hb σ
  refine comparison true hd ha (taper β σ L α) a.rate b.rate (fun _ _ => le_rfl) ?_
    (a.zero.trans b.zero.symm).le ht
  intro s hs
  have g := (le_abs_self _).trans (source_diff hd ha hs (profile true δ β σ s)
    (profile true δ β σ s) β)
  rw [sub_self,abs_zero,mul_zero,zero_add] at g
  apply clip_mono
  have e := le_mul_of_one_le_left (abs_nonneg (α-β)) hl
  have k : 0 < σ-L*|α-β| := (lt_max_iff.mp h).resolve_right (lt_irrefl _)
  rw [taper,max_eq_left k.le]
  linarith only [g,e]

theorem taper_family (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (hb : β ∈ Icc (0:ℝ) 1) (hs : σ ∈ Icc (0:ℝ) η)
    (hc : profile true δ β σ 1 ≤ 1/4) (hl : 1 ≤ L) (hw : σ ≤ L*β) :
    Family true δ η L (taper β σ L) := by
  have a := zero_le_one.trans hl
  refine ⟨hd,a,?_,fun x _ y _ => taper_lip β σ a x y,?_,?_⟩
  · intro x _
    rw [taper,abs_of_nonneg (le_max_right _ _)]
    exact max_le ((sub_le_self _ (mul_nonneg a (abs_nonneg _))).trans hs.2)
      (hs.1.trans hs.2)
  · intro _
    rw [taper,zero_sub,abs_neg,abs_of_nonneg hb.1]
    exact max_le (sub_nonpos.mpr hw) le_rfl
  intro _ x hx t ht
  rcases le_or_gt (taper β σ L x) 0 with k|k
  · exact lower_box hd hx k ht
  refine ⟨(profile_law true hd hx _).zero.symm.trans_le
    (directed_mono hd hx _ (left_mem_Icc.mpr zero_le_one) ht ht.1),?_⟩
  exact (taper_order hd hx hb hl σ ht k).trans
    ((directed_mono hd hb σ ht end_time ht.2).trans hc)

theorem forward_family (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (he : 0 ≤ η) (hb : β ∈ Ioc (0:ℝ) 1) :
    ∃ u L, Family true δ η L u ∧ profile true δ β (u β) 1 = top true δ η β := by
  have h : β ∈ Icc (0:ℝ) 1 := ⟨hb.1.le,hb.2⟩
  obtain ⟨s,hs,e⟩ := clipped_value hd h he
  let m := max 1 (s/β)
  have k := (div_le_iff₀ hb.1).mp (show s/β ≤ m from le_max_right _ _)
  exact ⟨taper β s m,m,taper_family hd h hs (e.trans_le (min_le_left _ _)) (le_max_left _ _) k,
    by rw [taper_center _ _ _ hs.1,e]⟩

end Families

section Sharpness

open TransportBound TransportScale TransportTransition TransportPlateau

variable {δ α β σ r t ε η : ℝ} {q : Bool}

open MeasureTheory

variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I] [DecidableEq I]
  {p : Flow C E I} {l h : I} {w : Scalar}
  {b U Q R : ℝ} {x : X}

theorem deviation_tol (q : Bool) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (ha : α ∈ Icc (0:ℝ) 1) : Continuous (fun e => deviation q δ e α) :=
  ((top_tol q hd ha).sub continuous_const).max (continuous_const.sub (bottom_tol q hd ha))

theorem lower_test (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (hr : uniform q p l h b U Q δ ε R)
    (he : η ∈ Ico (0:ℝ) ε) (hb : β ∈ Ioc (0:ℝ) 1) :
    deviation q δ η β ≤ R := by
  have k : β ∈ Icc (0:ℝ) 1 := ⟨hb.1.le,hb.2⟩
  have m := family_test d hp hz (bottom_family q hd he.1) he.2 k hr
  refine max_le ?_ (abs_sub_le_iff.mp m).2
  cases q
  · exact (abs_sub_le_iff.mp (family_test d hp hz (top_family hd he.1) he.2 k hr)).1
  obtain ⟨u,L,g,z⟩ := forward_family hd he.1 hb
  rw [← z]
  exact (abs_sub_le_iff.mp (family_test d hp hz g he.2 k hr)).1

theorem lower_rows (q : Bool) (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) (hr : uniform q p l h b U Q δ ε R) :
    radius q δ ε ≤ R := by
  rcases he.eq_or_lt with e|e
  · rw [← e,radius_zero q hd]
    exact nonnegative q d hp hz hd he hr
  apply (radius_iff q hd ε R).mpr
  have g (a) (ha : a ∈ Ioc (0:ℝ) 1) : deviation q δ ε a ≤ R := by
    have m : Continuous (fun z => deviation q δ z a) := deviation_tol q hd ⟨ha.1.le,ha.2⟩
    have n : ε ∈ closure (Ico (0:ℝ) ε) := by
      rw [closure_Ico e.ne]
      exact right_mem_Icc.mpr he
    exact le_on_closure (f:=fun z => deviation q δ z a) (g:=fun _ => R)
      (fun _ k => lower_test d hp hz hd hr k ha) m.continuousOn continuousOn_const n
  have k := closure_Ioc (show (0:ℝ) ≠ 1 from zero_ne_one)
  intro a ha
  exact le_on_closure (f:=deviation q δ ε) (g:=fun _ => R) g
    (by rw [k]; exact deviation_cont q hd ε) continuousOn_const (by rwa [k])

/-- No reference trajectory from a numerical PDE solver is needed.
The exact scalar envelope equals the least original-row certificate
for every nonnegative tolerance. -/
theorem uniform_iff (q : Bool) (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) :
    uniform q p l h b U Q δ ε R ↔ radius q δ ε ≤ R :=
  ⟨lower_rows q d hp hz hd he,upper_rows q d hp hz hd⟩

theorem least_radius (q : Bool) (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) :
    IsLeast {R | uniform q p l h b U Q δ ε R} (radius q δ ε) :=
  ⟨upper_rows q d hp hz hd le_rfl,fun _ => lower_rows q d hp hz hd he⟩

theorem prices (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) :
    price p l h b U Q δ ε = radius false δ ε ∧
    forwardPrice p l h b U Q δ ε = radius true δ ε :=
  ⟨(least_radius false d hp hz hd he).csInf_eq,(least_radius true d hp hz hd he).csInf_eq⟩

end Sharpness

end Kasumi.TransportEnvelope

end

#print axioms Kasumi.TransportEnvelope.growth_pos
#print axioms Kasumi.TransportEnvelope.clip_short
#print axioms Kasumi.TransportEnvelope.clip_mono
#print axioms Kasumi.TransportEnvelope.clip_exact
#print axioms Kasumi.TransportEnvelope.magnitude
#print axioms Kasumi.TransportEnvelope.source_nonneg
#print axioms Kasumi.TransportEnvelope.drift
#print axioms Kasumi.TransportEnvelope.source_diff
#print axioms Kasumi.TransportEnvelope.perturb
#print axioms Kasumi.TransportEnvelope.rate_lip
#print axioms Kasumi.TransportEnvelope.rate_cont
#print axioms Kasumi.TransportEnvelope.ode_data
#print axioms Kasumi.TransportEnvelope.profile_law
#print axioms Kasumi.TransportEnvelope.profile_est
#print axioms Kasumi.TransportEnvelope.stability
#print axioms Kasumi.TransportEnvelope.profile_label
#print axioms Kasumi.TransportEnvelope.profile_cont
#print axioms Kasumi.TransportEnvelope.parameter_cont
#print axioms Kasumi.TransportEnvelope.comparison
#print axioms Kasumi.TransportEnvelope.target_zero
#print axioms Kasumi.TransportEnvelope.target_level
#print axioms Kasumi.TransportEnvelope.target_cont
#print axioms Kasumi.TransportEnvelope.target_box
#print axioms Kasumi.TransportEnvelope.target_rate
#print axioms Kasumi.TransportEnvelope.target_source
#print axioms Kasumi.TransportEnvelope.target_deriv
#print axioms Kasumi.TransportEnvelope.profile_zero
#print axioms Kasumi.TransportEnvelope.profile_order
#print axioms Kasumi.TransportEnvelope.directed_mono
#print axioms Kasumi.TransportEnvelope.lower_box
#print axioms Kasumi.TransportEnvelope.lower_wall
#print axioms Kasumi.TransportEnvelope.source_order
#print axioms Kasumi.TransportEnvelope.profile_top
#print axioms Kasumi.TransportEnvelope.time_speed
#print axioms Kasumi.TransportEnvelope.target_bound
#print axioms Kasumi.TransportEnvelope.high_source
#print axioms Kasumi.TransportEnvelope.low_source
#print axioms Kasumi.TransportEnvelope.high_mono
#print axioms Kasumi.TransportEnvelope.low_mono
#print axioms Kasumi.TransportEnvelope.match_range
#print axioms Kasumi.TransportEnvelope.denom_bounds
#print axioms Kasumi.TransportEnvelope.denom_pos
#print axioms Kasumi.TransportEnvelope.clock_zero
#print axioms Kasumi.TransportEnvelope.clock_one
#print axioms Kasumi.TransportEnvelope.clock_box
#print axioms Kasumi.TransportEnvelope.clock_lower
#print axioms Kasumi.TransportEnvelope.clock_deriv
#print axioms Kasumi.TransportEnvelope.time_label
#print axioms Kasumi.TransportEnvelope.same_target
#print axioms Kasumi.TransportEnvelope.time_speed_match
#print axioms Kasumi.TransportEnvelope.time_source
#print axioms Kasumi.TransportEnvelope.time_upper
#print axioms Kasumi.TransportEnvelope.top_cont
#print axioms Kasumi.TransportEnvelope.top_tol
#print axioms Kasumi.TransportEnvelope.bottom_tol
#print axioms Kasumi.TransportEnvelope.deviation_cont
#print axioms Kasumi.TransportEnvelope.radius_max
#print axioms Kasumi.TransportEnvelope.radius_iff
#print axioms Kasumi.TransportEnvelope.bottom_le
#print axioms Kasumi.TransportEnvelope.le_top
#print axioms Kasumi.TransportEnvelope.radius_zero
#print axioms Kasumi.TransportEnvelope.normalized_rate
#print axioms Kasumi.TransportEnvelope.profile_upper
#print axioms Kasumi.TransportEnvelope.profile_lower
#print axioms Kasumi.TransportEnvelope.tube_bound
#print axioms Kasumi.TransportEnvelope.upper_rows
#print axioms Kasumi.TransportEnvelope.row_point
#print axioms Kasumi.TransportEnvelope.nonnegative
#print axioms Kasumi.TransportEnvelope.terminal_label
#print axioms Kasumi.TransportEnvelope.mask_c1
#print axioms Kasumi.TransportEnvelope.mask_sign
#print axioms Kasumi.TransportEnvelope.mask_pos
#print axioms Kasumi.TransportEnvelope.bump_c1
#print axioms Kasumi.TransportEnvelope.bump_self
#print axioms Kasumi.TransportEnvelope.bump_sign
#print axioms Kasumi.TransportEnvelope.supported
#print axioms Kasumi.TransportEnvelope.exists_mesh
#print axioms Kasumi.TransportEnvelope.Mesh.coeff_c1
#print axioms Kasumi.TransportEnvelope.Mesh.positive
#print axioms Kasumi.TransportEnvelope.Mesh.unit
#print axioms Kasumi.TransportEnvelope.Mesh.localize
#print axioms Kasumi.TransportEnvelope.Mesh.constant
#print axioms Kasumi.TransportEnvelope.Mesh.le_mean
#print axioms Kasumi.TransportEnvelope.Mesh.mean_le
#print axioms Kasumi.TransportEnvelope.Mesh.mean_error
#print axioms Kasumi.TransportEnvelope.Mesh.mean_eq
#print axioms Kasumi.TransportEnvelope.Mesh.interpolate
#print axioms Kasumi.TransportEnvelope.Mesh.wall
#print axioms Kasumi.TransportEnvelope.modulus_nonneg
#print axioms Kasumi.TransportEnvelope.sample_lip
#print axioms Kasumi.TransportEnvelope.sample_error
#print axioms Kasumi.TransportEnvelope.Mesh.sheet_zero
#print axioms Kasumi.TransportEnvelope.Mesh.sheet_at
#print axioms Kasumi.TransportEnvelope.Mesh.sheet_wall
#print axioms Kasumi.TransportEnvelope.Mesh.sheet_box
#print axioms Kasumi.TransportEnvelope.Mesh.rate_nonneg
#print axioms Kasumi.TransportEnvelope.Mesh.sheet_deriv
#print axioms Kasumi.TransportEnvelope.Mesh.field_c1
#print axioms Kasumi.TransportEnvelope.Mesh.field_zero
#print axioms Kasumi.TransportEnvelope.Mesh.field_rate
#print axioms Kasumi.TransportEnvelope.Mesh.field_forward
#print axioms Kasumi.TransportEnvelope.cost_pos
#print axioms Kasumi.TransportEnvelope.Mesh.sheet_error
#print axioms Kasumi.TransportEnvelope.Mesh.rate_error
#print axioms Kasumi.TransportEnvelope.Mesh.residual
#print axioms Kasumi.TransportEnvelope.realize
#print axioms Kasumi.TransportEnvelope.family_test
#print axioms Kasumi.TransportEnvelope.bottom_family
#print axioms Kasumi.TransportEnvelope.top_family
#print axioms Kasumi.TransportEnvelope.positive_identity
#print axioms Kasumi.TransportEnvelope.clipped_value
#print axioms Kasumi.TransportEnvelope.taper_center
#print axioms Kasumi.TransportEnvelope.taper_lip
#print axioms Kasumi.TransportEnvelope.taper_order
#print axioms Kasumi.TransportEnvelope.taper_family
#print axioms Kasumi.TransportEnvelope.forward_family
#print axioms Kasumi.TransportEnvelope.deviation_tol
#print axioms Kasumi.TransportEnvelope.lower_test
#print axioms Kasumi.TransportEnvelope.lower_rows
#print axioms Kasumi.TransportEnvelope.uniform_iff
#print axioms Kasumi.TransportEnvelope.least_radius
#print axioms Kasumi.TransportEnvelope.prices
