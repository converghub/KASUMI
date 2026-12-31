import transport_transition
import Mathlib.Analysis.ODE.PicardLindelof

/-! Exact terminal reachability and least full-tube radii.

For the two co-moving heat carriers and 0 < δ ≤ 1/4, two scalar
initial value problems determine both endpoints at the terminal
centre of the material tube. Every intermediate value lifts to a C¹
field satisfying the original constituent-row tolerances. The signed
and forward-constrained terminal intervals hold at all ε ≥ 0.

The full-tube least uniform radii are evaluated on stated branches
using a comparison valid across all material labels. Two explicit
ranges give elementary formulas without solving the auxiliary ODEs.
The results concern the specified exchange model and unit time tube. -/

noncomputable section
namespace Kasumi.TransportPlateau
open Set Coupled General

section Central

open TransportBound TransportScale TransportTransition

variable {δ t ε σ r : ℝ}

def speed (t : ℝ) := t/(2*(1+t^2)^2)

def flow (δ σ t u : ℝ) := 2*speed t*Trigger.shape δ u+σ

def baseline (δ t : ℝ) := lift δ (amplitude t)

def terminal (δ : ℝ) := 1/64 + δ/4

theorem speed_level (b U Q : ℝ) (x : X) :
    Trigger.speed b U Q x = level b U Q x * speed (x 0) := by
  unfold Trigger.speed level speed
  field_simp
  ring

theorem speed_cont : Continuous speed :=
  continuous_id.div (continuous_const.mul
    ((continuous_const.add (continuous_id.pow 2)).pow 2)) (fun _ => ne_of_gt (by positivity))

theorem speed_range (ht : t ∈ Icc (0:ℝ) 1) : speed t ∈ Icc (0:ℝ) (1/4) := by
  have z := ht.1
  refine ⟨by unfold speed; positivity,?_⟩
  rw [speed,div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg (t-1),sq_nonneg t,sq_nonneg (t^2)]

theorem amplitude_rate (t : ℝ) : HasDerivAt amplitude (speed t) t := by
  have d := (hasDerivAt_id' t).pow 2
  refine (d.div ((d.const_add 1).const_mul 4) (by positivity)).congr_deriv ?_
  unfold speed
  norm_num
  field_simp
  ring

theorem amplitude_zero : amplitude 0 = 0 := by norm_num [amplitude]

theorem amplitude_one : amplitude 1 = 1/8 := by norm_num [amplitude]

theorem exact_zero (δ : ℝ) : baseline δ 0 = 0 := by rw [baseline,amplitude_zero,lift_zero]

theorem exact_one (δ : ℝ) : baseline δ 1 = terminal δ := by
  rw [baseline,amplitude_one,lift_nonneg _ (by norm_num),terminal]
  ring

theorem exact_rate (δ t : ℝ) :
    HasDerivAt (baseline δ) (2*speed t*(δ+amplitude t)) t := by
  refine ((lift_rate δ _).comp t (amplitude_rate t)).congr_deriv ?_
  rw [TransportBound.slope,max_eq_left (amplitude_nonneg _)]
  ring

theorem center_clock : Clock 1 amplitude speed where
  zero := amplitude_zero
  box t ht := ⟨amplitude_nonneg t,(amplitude_small ht).trans (by norm_num)⟩
  speed _ ht := (speed_range ht).1
  da t _ := amplitude_rate t

theorem flow_lip (hd : 0 < δ) (σ : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x y : ℝ) :
    |flow δ σ t x-flow δ σ t y| ≤ Trigger.gain δ*|x-y| := by
  obtain ⟨hn,hu⟩ := speed_range ht
  rw [flow,flow,add_sub_add_right_eq_sub,← mul_sub,abs_mul,
    abs_of_nonneg (show 0 ≤ 2*speed t by positivity)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hu])).trans
    (Trigger.shape_lip hd x y)

theorem flow_lipschitz (hd : 0 < δ) (σ : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    LipschitzWith (Trigger.gain δ).toNNReal (flow δ σ t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (Trigger.gain_nonneg _)]
  exact flow_lip hd σ ht x y

theorem flow_bound (hd : δ ∈ Ioc (0:ℝ) (1/4)) (σ : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) : ‖flow δ σ t x‖ ≤ 1+|σ| := by
  obtain ⟨hn,hu⟩ := speed_range ht
  obtain ⟨hl,hh⟩ := shape_range hd x
  rw [flow,Real.norm_eq_abs]
  apply le_trans (abs_add_le _ _)
  rw [abs_of_nonneg (show 0 ≤ 2*speed t*Trigger.shape δ x by positivity)]
  linarith only [mul_le_mul hu hh hl (by norm_num)]

theorem flow_cont (hd : 0 < δ) (σ : ℝ) {z : ℝ → ℝ}
    (hz : Continuous z) : Continuous (fun t => flow δ σ t (z t)) := by
  have k : LipschitzWith (Trigger.gain δ).toNNReal (Trigger.shape δ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (Trigger.gain_nonneg _)]
    exact Trigger.shape_lip hd x y
  exact ((continuous_const.mul speed_cont).mul (k.continuous.comp hz)).add continuous_const

end Central

section Picard

open TransportBound TransportScale TransportTransition

variable {δ t ε σ r : ℝ}

/-- The auxiliary scalar solution is required only on [0,1], with
a continuously differentiable extension to real times. -/
structure ODE (F : ℝ → ℝ → ℝ) (z : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 z
  zero : z 0 = 0
  rate : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt z (F t (z t)) t

abbrev Law (δ σ : ℝ) := ODE (flow δ σ)

theorem picard (hd : δ ∈ Ioc (0:ℝ) (1/4)) (σ : ℝ) :
    IsPicardLindelof (flow δ σ) 0 0 1 0 (Trigger.gain δ).toNNReal (1+|σ|) (1+|σ|) where
  ht₀ := left_mem_Icc.mpr zero_le_one
  hR := by positivity
  lipschitz _ ht := (flow_lipschitz hd.1 σ ht).lipschitzOnWith
  cont x _ := (flow_cont hd.1 σ (z:=fun _ => x) continuous_const).continuousOn
  norm_le _ ht x _ := flow_bound hd σ ht x
  C_mul_le_R := by simp

theorem exists_ode {F : ℝ → ℝ → ℝ} {R : ℝ} {K : NNReal}
    (p : IsPicardLindelof F 0 0 1 0 K R R)
    (c : ∀ {f : ℝ → ℝ}, Continuous f → Continuous (fun t => F t (f t))) :
    ∃ z, ODE F z := by
  obtain ⟨f,h0,hf⟩ := p.exists_forall_hasDerivWithinAt_Icc_eq 0
  have fc : ContinuousOn f (Icc (0:ℝ) 1) :=
    fun t h => (hf t h).continuousWithinAt
  let z := f ∘ (fun t => (projIcc (0:ℝ) 1 zero_le_one t : ℝ))
  have zc : Continuous z :=
    fc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun s => (projIcc (0:ℝ) 1 zero_le_one s).2)
  have ze (u) (hu : u ∈ Icc (0:ℝ) 1) : z u = f u := by
    rw [show z u = f (projIcc (0:ℝ) 1 zero_le_one u) from rfl,projIcc_of_mem _ hu]
  let g := fun u => F u (z u)
  have gc : Continuous g := c zc
  let y := fun t => ∫ u in (0:ℝ)..t, g u
  have dy (t : ℝ) : HasDerivAt y (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (gc.intervalIntegrable _ _)
      (gc.stronglyMeasurableAtFilter _ _) gc.continuousAt
  have eq (t) (ht : t ∈ Icc (0:ℝ) 1) : y t = z t := by
    have i : Icc 0 t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right ht.2
    have c : ContinuousOn f (uIcc 0 t) := by
      rw [uIcc_of_le ht.1]
      exact fc.mono i
    have k (s) (hs : s ∈ Ioo (min 0 t) (max 0 t)) :
        HasDerivWithinAt f (g s) (Ioi s) s := by
      rw [min_eq_left ht.1,max_eq_right ht.1] at hs
      have h : s ∈ Ioo (0:ℝ) 1 := ⟨hs.1,hs.2.trans_le ht.2⟩
      have d := hf s (Ioo_subset_Icc_self h)
      rw [show g s = F s (z s) by rfl,ze _ (Ioo_subset_Icc_self h)]
      exact (d.hasDerivAt (Icc_mem_nhds h.1 h.2)).hasDerivWithinAt
    have e := intervalIntegral.integral_eq_sub_of_hasDeriv_right c k
      (gc.intervalIntegrable 0 t)
    rw [h0,sub_zero,← ze _ ht] at e
    exact e
  refine ⟨y,?_,by simp [y],?_⟩
  · apply contDiff_one_iff_deriv.mpr
    refine ⟨fun t => (dy t).differentiableAt,?_⟩
    rw [show deriv y = g from funext fun t => (dy t).deriv]
    exact gc
  intro t ht
  exact (dy t).congr_deriv (by rw [eq t ht])

theorem exists_law (hd : δ ∈ Ioc (0:ℝ) (1/4)) (σ : ℝ) :
    ∃ z, Law δ σ z := exists_ode (picard hd σ) (flow_cont hd.1 σ)

def center (δ σ : ℝ) : ℝ → ℝ :=
  if hd : δ ∈ Ioc (0:ℝ) (1/4) then Classical.choose (exists_law hd σ) else 0

theorem central (hd : δ ∈ Ioc (0:ℝ) (1/4)) (σ : ℝ) : Law δ σ (center δ σ) := by
  rw [center,dif_pos hd]
  exact Classical.choose_spec (exists_law hd σ)

end Picard

section Order

open TransportBound TransportScale TransportTransition

variable {δ t ε σ r : ℝ}

/-- One-sided comparison, including a constant perturbation. -/
theorem compare {f g : ℝ → ℝ} {K b : ℝ} (hk : 0 ≤ K) (hb : 0 ≤ b)
    (d : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (g s) s) (h0 : f 0 ≤ 0)
    (h : ∀ s ∈ Icc (0:ℝ) 1, 0 < f s → g s ≤ K*f s + b)
    (ht : t ∈ Icc (0:ℝ) 1) : f t ≤ Real.exp (K*t)*(b*t) := by
  have i : Icc 0 t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right ht.2
  have e (s) (hs : s ∈ Icc 0 t) := ((hasDerivAt_id' s).const_mul b).sub
    ((((hasDerivAt_id' s).const_mul K).neg.exp).mul (d s (i hs)))
  have u : 0 ≤ b*t-Real.exp (-(K*t))*f t := by
    refine barrier (f:=fun s => b*s-Real.exp (-(K*s))*f s) ht.1 e
      (by simp [h0]) ?_
    intro s hs he
    have hn := hs.1
    have a := Real.exp_pos (-(K*s))
    have k : 0 < f s := by
      have l : 0 < Real.exp (-(K*s))*f s :=
        (mul_nonneg hb hn).trans_lt (sub_neg.mp he)
      exact pos_of_mul_pos_right l a.le
    have q := mul_le_mul_of_nonneg_left (h s (i hs) k) a.le
    have j := mul_le_of_le_one_left hb
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hk hn)))
    linarith only [q,j]
  rw [Real.exp_neg,inv_mul_eq_div] at u
  exact (div_le_iff₀' (Real.exp_pos _)).mp (sub_nonneg.mp u)

theorem no_cross {f g : ℝ → ℝ} {K : ℝ} (hk : 0 ≤ K)
    (d : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (g s) s) (h0 : f 0 ≤ 0)
    (h : ∀ s ∈ Icc (0:ℝ) 1, 0 < f s → g s ≤ K*f s)
    (ht : t ∈ Icc (0:ℝ) 1) : f t ≤ 0 := by
  simpa only [zero_mul,mul_zero] using
    compare hk (le_refl (0:ℝ)) d h0 (fun s hs e => by rw [add_zero]; exact h s hs e) ht

theorem flow_order (hd : 0 < δ) {b x y : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (h : y ≤ x) (he : σ-r ≤ b) :
    flow δ σ t x - flow δ r t y ≤ Trigger.gain δ*(x-y) + b := by
  have k := (le_abs_self _).trans (flow_lip hd r ht x y)
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at k
  unfold flow at k ⊢
  linarith only [k,he]

variable {z w f g : ℝ → ℝ}

theorem order (hd : 0 < δ)
    (hz : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt z (flow δ (f s) s (z s)) s)
    (hw : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt w (flow δ (g s) s (w s)) s)
    (h0 : z 0 ≤ w 0) (h : ∀ s ∈ Icc (0:ℝ) 1, f s ≤ g s)
    (ht : t ∈ Icc (0:ℝ) 1) : z t ≤ w t := by
  apply sub_nonpos.mp
  refine no_cross (f := fun s => z s-w s) (Trigger.gain_nonneg δ)
    (fun s hs => (hz s hs).sub (hw s hs)) (sub_nonpos.mpr h0) ?_ ht
  intro s hs e
  exact (flow_order hd hs (sub_pos.mp e).le
    (sub_nonpos.mpr (h s hs))).trans_eq (add_zero _)

theorem law_order (hd : 0 < δ) (hz : Law δ σ z) (hw : Law δ r w)
    (he : σ ≤ r) (ht : t ∈ Icc (0:ℝ) 1) : z t ≤ w t :=
  order hd (f:=fun _ => σ) (g:=fun _ => r) hz.rate hw.rate
    (hz.zero.le.trans hw.zero.symm.le) (fun _ _ => he) ht

theorem law_unique (hd : 0 < δ) (hz : Law δ σ z) (hw : Law δ σ w)
    (ht : t ∈ Icc (0:ℝ) 1) : z t = w t :=
  (law_order hd hz hw le_rfl ht).antisymm (law_order hd hw hz le_rfl ht)

theorem sensitivity (hd : 0 < δ) (hz : Law δ σ z) (hw : Law δ r w) :
    z 1-w 1 ≤ Real.exp (Trigger.gain δ)*|σ-r| := by
  have k := compare (f := fun s => z s-w s) (Trigger.gain_nonneg δ) (abs_nonneg (σ-r))
    (fun s hs => (hz.rate s hs).sub (hw.rate s hs)) (by simp [hz.zero,hw.zero])
    (fun _ hs he => flow_order hd hs (sub_pos.mp he).le (le_abs_self _))
    (right_mem_Icc.mpr zero_le_one)
  simpa only [mul_one] using k

def endValue (δ σ : ℝ) := center δ σ 1

theorem end_cont (hd : δ ∈ Ioc (0:ℝ) (1/4)) : Continuous (endValue δ) := by
  have k : LipschitzWith (Real.exp (Trigger.gain δ)).toNNReal (endValue δ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (Real.exp_pos _).le,abs_sub_le_iff]
    refine ⟨sensitivity hd.1 (central hd x) (central hd y),?_⟩
    rw [abs_sub_comm]
    exact sensitivity hd.1 (central hd y) (central hd x)
  exact k.continuous

end Order

section Rise

open TransportBound TransportScale TransportTransition

variable {δ t ε σ r : ℝ}

def rise (δ ε t : ℝ) := center δ ε t - baseline δ t

def Active (δ ε : ℝ) := endValue δ ε ≤ 1/4

theorem end_time : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one

theorem exact_small (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ht : t ∈ Icc (0:ℝ) 1) :
    baseline δ t ≤ 1/4 :=
  (lift_small hd.2 (center_clock.box _ ht)).trans (by norm_num)

theorem exact_law (hd : δ ∈ Ioc (0:ℝ) (1/4)) : Law δ 0 (baseline δ) := by
  refine ⟨?_,exact_zero _,?_⟩
  · apply contDiff_one_iff_deriv.mpr
    refine ⟨fun s => (exact_rate δ s).differentiableAt,?_⟩
    rw [show deriv (baseline δ) = (fun s => 2*speed s*(δ+amplitude s)) from
      funext fun s => (exact_rate δ s).deriv]
    exact (continuous_const.mul speed_cont).mul (continuous_const.add
      (continuous_iff_continuousAt.mpr fun s => (amplitude_rate s).continuousAt))
  intro t ht
  have k := active_slope hd.1 (show lift δ (amplitude t) ≤ 1/4 from exact_small hd ht)
  rw [TransportBound.slope,max_eq_left (amplitude_nonneg t)] at k
  refine (exact_rate δ _).congr_deriv ?_
  rw [flow,baseline,show Trigger.shape δ (lift δ (amplitude t)) =
    δ + amplitude t by linarith only [k],add_zero]

theorem center_zero (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ht : t ∈ Icc (0:ℝ) 1) :
    center δ 0 t = baseline δ t :=
  law_unique hd.1 (central hd 0) (exact_law hd) ht

theorem end_zero (hd : δ ∈ Ioc (0:ℝ) (1/4)) : endValue δ 0 = terminal δ :=
  (center_zero hd end_time).trans (exact_one _)

theorem center_mono (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) :
    MonotoneOn (center δ ε) (Icc (0:ℝ) 1) := by
  have d := (central hd ε).rate
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun t ht => (d _ ht).continuousAt.continuousWithinAt)
    (fun t ht => (d _ (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => add_nonneg
      (mul_nonneg (mul_nonneg zero_le_two (speed_range (interior_subset ht)).1)
        (shape_range hd _).1) he)

theorem center_le (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) (hs : σ ≤ ε)
    (ht : t ∈ Icc (0:ℝ) 1) : center δ σ t ≤ endValue δ ε :=
  (law_order hd.1 (central hd σ) (central hd ε) hs ht).trans
    (center_mono hd he ht end_time ht.2)

theorem rise_nonneg (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε)
    (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ rise δ ε t :=
  sub_nonneg.mpr (law_order hd.1 (exact_law hd) (central hd ε) he ht)

theorem rise_zero (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ε : ℝ) : rise δ ε 0 = 0 := by
  rw [rise,(central hd ε).zero,exact_zero,sub_zero]

theorem rise_one (δ ε : ℝ) : rise δ ε 1 = endValue δ ε-terminal δ := by
  rw [rise,exact_one,endValue]

theorem rise_bound (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) :
    rise δ ε 1 ≤ ε+phase δ ε/4 := by
  have b : Budget 1 (center δ ε) (fun _ => ε) (fun s => s*ε) (fun _ => ε) :=
    ⟨by simp [(central hd ε).zero],
      fun s _ => ((hasDerivAt_id' s).mul_const ε).congr_deriv (one_mul _),
      fun _ _ => (abs_of_nonneg he).le⟩
  have h := TransportBound.upper hd.1 zero_le_one center_clock (central hd ε).rate b
  have g := excess hd.1 (amplitude_nonneg 1) he
  rw [rise,baseline,amplitude_one]
  rw [amplitude_one,one_mul] at h
  rw [amplitude_one] at g
  linarith only [g,h]

theorem active_of_bound (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε)
    (h : terminal δ + ε + phase δ ε/4 ≤ 1/4) : Active δ ε := by
  have k := rise_bound hd he
  rw [rise_one] at k
  exact le_trans (by linarith only [k] : endValue δ ε ≤ _) h

end Rise

section Gaps

open TransportBound TransportScale TransportTransition

variable {δ t ε σ r : ℝ}

variable {α a B p P g D z : ℝ}

theorem shape_sq (δ : ℝ) (hz : z ∈ Icc (0:ℝ) (1/4)) :
    (Trigger.shape δ z)^2 = δ^2 + z := by
  rw [Trigger.shape,Trigger.cut_active hz.2,mul_one,Trigger.root,Trigger.active,
    max_eq_left hz.1,min_eq_right (by linarith only [hz.2])]
  exact Real.sq_sqrt (add_nonneg (sq_nonneg _) hz.1)

theorem shape_gap (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : 0 ≤ a) (hk : lift δ a ≤ z)
    (h : z ≤ 1/4) : δ + a ≤ Trigger.shape δ z := by
  have hb : 0 ≤ z := (lift_zero δ).symm.trans_le
    (((lift_strict hd.1).monotone ha).trans hk)
  have k := shape_sq δ ⟨hb,h⟩
  rw [lift_nonneg _ ha] at hk
  exact le_of_sq_le_sq (by linarith only [k,hk]) (shape_range hd _).1

theorem weighted_gap (hα : α ∈ Icc (0:ℝ) 1) (hp : 0 ≤ p) (hg : 0 ≤ g)
    (hm : α*P ≤ p) (hk : z^2 = p^2+D) (hq : D = 2*P*g+g^2) :
    α*(z-p) ≤ g := by
  rw [mul_sub,sub_le_iff_le_add']
  have a := hα.1
  apply le_of_sq_le_sq _ (by positivity)
  have k := mul_le_mul_of_nonneg_right hm (mul_nonneg a hg)
  have q := mul_le_of_le_one_left (sq_nonneg g)
    (pow_le_one₀ a hα.2 (n:=2))
  rw [mul_pow,hk,hq]
  linarith only [k,q]

/-- For the same positive error, the maximum excess in the source
term occurs at the tube centre while that trajectory is active. -/
theorem shape_transfer (hd : δ ∈ Ioc (0:ℝ) (1/4)) (hα : α ∈ Icc (0:ℝ) 1)
    (hB : 0 ≤ B) (ha : a = α*B) (hD : 0 ≤ D)
    (h : lift δ B+D ≤ 1/4) :
    α*(Trigger.shape δ (lift δ a+D) - (δ+a)) ≤
      Trigger.shape δ (lift δ B+D) - (δ+B) := by
  have hn := hd.1.le
  have h0 : 0 ≤ a := ha.symm ▸ mul_nonneg hα.1 hB
  have hu : a ≤ B := ha.trans_le (mul_le_of_le_one_left hB hα.2)
  have q : lift δ a+D ∈ Icc (0:ℝ) (1/4) :=
    ⟨add_nonneg ((lift_zero δ).symm.trans_le ((lift_strict hd.1).monotone h0)) hD,
      (add_le_add_right ((lift_strict hd.1).monotone hu) _).trans h⟩
  have m : 0 ≤ lift δ B+D :=
    add_nonneg ((lift_zero δ).symm.trans_le ((lift_strict hd.1).monotone hB)) hD
  have k := shape_gap hd hB (le_add_of_nonneg_right hD) h
  refine weighted_gap (D:=D) (P:=δ+B) hα (add_nonneg hn h0) (sub_nonneg.mpr k) ?_ ?_ ?_
  · rw [mul_add,ha]
    exact add_le_add_right (mul_le_of_le_one_left hn hα.2) _
  · rw [shape_sq δ q,lift_nonneg _ h0]
    ring
  have e := shape_sq δ ⟨m,h⟩
  rw [lift_nonneg _ hB] at e ⊢
  linarith only [e]

theorem rise_rate (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ε : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt (rise δ ε)
    (2*speed t*(Trigger.shape δ (center δ ε t) - (δ+amplitude t))+ε) t := by
  refine (((central hd ε).rate t ht).sub (exact_rate δ _)).congr_deriv ?_
  rw [flow]
  ring

theorem rise_mono (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) (h : Active δ ε) :
    MonotoneOn (rise δ ε) (Icc (0:ℝ) 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun _ ht => (rise_rate hd ε ht).continuousAt.continuousWithinAt)
    (fun _ ht => (rise_rate hd ε (interior_subset ht)).hasDerivWithinAt) ?_
  intro t ht
  have u := interior_subset ht
  have k := shape_gap hd (amplitude_nonneg t) (sub_nonneg.mp (rise_nonneg hd he u))
    ((center_le hd he le_rfl u).trans h)
  exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two (speed_range u).1)
    (sub_nonneg.mpr k)) he

end Gaps

section Pointwise

open TransportBound TransportScale TransportTransition


variable {δ t ε α : ℝ} {a v y r : ℝ → ℝ}

variable (p : TransportScale.Path δ α ε a v y r)
include p

theorem line_speed (ht : t ∈ Icc (0:ℝ) 1) : v t = α*speed t := by
  have d := p.clock.da t ht
  rw [show a = (fun s => α * amplitude s) from funext p.amp] at d
  exact d.unique ((amplitude_rate _).const_mul α)

theorem line_rate (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun s => lift δ (a s)) (2*v t*(δ+a t)) t := by
  refine ((lift_rate δ _).comp t (p.clock.da _ ht)).congr_deriv ?_
  rw [TransportBound.slope,max_eq_left (p.clock.box _ ht).1]
  ring

theorem line_amp (ht : t ∈ Icc (0:ℝ) 1) : a t ≤ 1/8 :=
  (p.amp t).trans_le ((mul_le_of_le_one_left (amplitude_nonneg t) p.level.2).trans
    (amplitude_small ht))

theorem line_cap (ht : t ∈ Icc (0:ℝ) 1) : lift δ (a t) ≤ terminal δ := by
  rw [← exact_one,baseline,amplitude_one]
  exact (lift_strict p.reg.1).monotone (line_amp p ht)

theorem line_high (h : Active δ ε) (ht : t ∈ Icc (0:ℝ) 1) :
    y t - lift δ (a t) ≤ rise δ ε t := by
  have hd := p.reg
  have he := p.error_nonneg
  apply sub_nonpos.mp
  refine no_cross (f:=fun s => y s-lift δ (a s)-rise δ ε s) (Trigger.gain_nonneg δ)
    (fun s hs => ((p.flow s hs).sub (line_rate p hs)).sub (rise_rate hd ε hs))
    (by simp [p.zero,p.clock.zero,lift_zero,rise_zero hd]) ?_ ht
  intro s hs e
  dsimp only at e ⊢
  let z := lift δ (a s) + rise δ ε s
  have e' : z ≤ y s := by unfold z; linarith only [e]
  have m : lift δ (amplitude s) + rise δ ε s = center δ ε s := by
    rw [rise,baseline,add_sub_cancel]
  have k := shape_transfer hd p.level (amplitude_nonneg s)
    (p.amp s) (rise_nonneg hd he hs) (m.trans_le ((center_le hd he le_rfl hs).trans h))
  rw [m] at k
  have q := mul_le_mul_of_nonneg_left k (mul_nonneg zero_le_two (speed_range hs).1)
  have h₁ : 2*v s ≤ 1 := by
    rw [line_speed p hs]
    have a := mul_le_of_le_one_left (speed_range hs).1 p.level.2
    linarith only [a,(speed_range hs).2]
  have v0 := mul_nonneg zero_le_two (p.clock.speed s hs)
  have l := (mul_le_mul_of_nonneg_left (le_abs_self _) v0).trans ((mul_le_of_le_one_left
    (abs_nonneg (Trigger.shape δ (y s)-Trigger.shape δ z)) h₁).trans
      (Trigger.shape_lip hd.1 (y s) z))
  rw [abs_of_nonneg (sub_nonneg.mpr e')] at l
  rw [line_speed p hs] at l ⊢
  unfold z at l
  linarith only [q,l,(abs_le.mp (p.bound s hs)).2]

theorem line_low (ht : t ∈ Icc (0:ℝ) 1) : 2*δ*a t-ε*t ≤ y t := by
  have i : Icc 0 t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right ht.2
  apply sub_nonneg.mp
  refine barrier (f := fun s => y s-(2*δ*a s-ε*s)) ht.1
    (fun s hs => (p.flow s (i hs)).sub (((p.clock.da s (i hs)).const_mul (2*δ)).sub
      ((hasDerivAt_id' s).const_mul ε)))
    (by simp [p.zero,p.clock.zero]) ?_
  intro s hs k
  dsimp only at k ⊢
  have w : y s ≤ 1/4 := by
    have j := mul_le_mul p.reg.2 (line_amp p (i hs)) (p.clock.box _ (i hs)).1 (by norm_num)
    linarith only [j,k,mul_nonneg p.error_nonneg hs.1]
  have g : δ ≤ Trigger.shape δ (y s) := by
    rw [Trigger.shape,Trigger.cut_active w,mul_one]
    exact Trigger.root_lower p.reg.1.le _
  linarith only [mul_le_mul_of_nonneg_left g (p.clock.speed s (i hs)),
    (abs_le.mp (p.bound s (i hs))).1]

theorem line_deficit (ht : t ∈ Icc (0:ℝ) 1) :
    lift δ (a t) - y t ≤ 1/64 + ε := by
  rw [lift_nonneg δ (p.clock.box _ ht).1]
  linarith only [pow_le_pow_left₀ (p.clock.box _ ht).1 (line_amp p ht) 2,
    mul_le_of_le_one_right p.error_nonneg ht.2,line_low p ht]

end Pointwise

section Bottom

open TransportBound TransportScale TransportTransition

variable {δ t ε σ r : ℝ}

def floorLine (δ ε t : ℝ) := 2*δ*amplitude t-ε*t

theorem floor_rate (δ ε t : ℝ) :
    HasDerivAt (floorLine δ ε) (2*δ*speed t-ε) t := by
  simpa only [mul_one] using ((amplitude_rate t).const_mul (2*δ)).sub
    ((hasDerivAt_id' t).const_mul ε)

theorem floor_zero (δ ε : ℝ) : floorLine δ ε 0 = 0 := by simp [floorLine,amplitude_zero]

theorem floor_one (δ ε : ℝ) : floorLine δ ε 1 = δ/4-ε := by
  rw [floorLine,amplitude_one]
  ring

theorem floor_law (hd : 0 < δ) (he : δ/4 ≤ ε) : Law δ (-ε) (floorLine δ ε) := by
  refine ⟨?_,floor_zero _ _,?_⟩
  · apply contDiff_one_iff_deriv.mpr
    refine ⟨fun t => (floor_rate δ ε t).differentiableAt,?_⟩
    rw [show deriv (floorLine δ ε) = (fun t => 2*δ*speed t-ε) from
      funext fun t => (floor_rate δ ε t).deriv]
    exact (continuous_const.mul speed_cont).sub continuous_const
  intro t ht
  have g : amplitude t ≤ t/8 := by
    rw [amplitude,div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg ht.1 (sq_nonneg (t-1))]
  have h : floorLine δ ε t ≤ 0 := by
    rw [floorLine]
    linarith only [mul_le_mul_of_nonneg_left g hd.le,mul_le_mul_of_nonneg_right he ht.1]
  refine (floor_rate δ ε t).congr_deriv ?_
  rw [flow,Trigger.shape,Trigger.cut_active (h.trans (by norm_num)),Trigger.root,
    Trigger.active,max_eq_right h,min_eq_right zero_le_one,add_zero,Real.sqrt_sq hd.le]
  ring

theorem floor_exact (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : δ/4 ≤ ε) :
    endValue δ (-ε) = δ/4-ε :=
  (law_unique hd.1 (central hd _) (floor_law hd.1 he) end_time).trans (floor_one _ _)

theorem floor_mono (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) :
    MonotoneOn (fun t => center δ (-ε) t - floorLine δ ε t) (Icc (0:ℝ) 1) := by
  have d (s) (hs : s ∈ Icc (0:ℝ) 1) :=
    ((central hd (-ε)).rate _ hs).sub (floor_rate δ ε s)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun _ hs => (d _ hs).continuousAt.continuousWithinAt)
    (fun _ hs => (d _ (interior_subset hs)).hasDerivWithinAt) ?_
  intro t ht
  have u := interior_subset ht
  have k := (law_order hd.1 (central hd (-ε)) (exact_law hd) (neg_nonpos.mpr he) u).trans
    (exact_small hd u)
  rw [flow,Trigger.shape,Trigger.cut_active k,mul_one]
  linarith only [mul_le_mul_of_nonneg_left (Trigger.root_lower hd.1.le (center δ (-ε) t))
    (speed_range u).1]

/-- The affine-in-tolerance formula for the minimum reachable terminal
transfer has a necessary and sufficient threshold. -/
theorem floor_iff (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) :
    endValue δ (-ε) = δ/4-ε ↔ δ/4 ≤ ε := by
  refine ⟨?_,floor_exact hd⟩
  intro e
  by_contra! hl
  have h : center δ (-ε) 1 = δ/4-ε := e
  have q (s) (hs : s ∈ Icc (0:ℝ) 1) : center δ (-ε) s = floorLine δ ε s := by
    have k := floor_mono hd he (left_mem_Icc.mpr zero_le_one) hs hs.1
    have m := floor_mono hd he hs end_time hs.2
    dsimp only at k m
    rw [(central hd (-ε)).zero,floor_zero] at k
    rw [h,floor_one] at m
    linarith only [k,m]
  have den := uniqueDiffOn_Icc (show (0:ℝ) < 1 from zero_lt_one) 1 end_time
  have n := ((central hd (-ε)).rate 1 end_time).hasDerivWithinAt.derivWithin den
  have j := ((floor_rate δ ε 1).hasDerivWithinAt.congr q (q 1 end_time)).derivWithin den
  rw [j,flow,speed] at n
  have a : Trigger.shape δ (center δ (-ε) 1) = δ := by linarith only [n]
  have b := shape_sq δ (show center δ (-ε) 1 ∈ Icc (0:ℝ) (1/4) from
    ⟨by linarith only [hl,h],by linarith only [h,he,hd.2]⟩)
  rw [a,h] at b
  linarith only [hl,b]

end Bottom

section Positive

open TransportBound TransportScale TransportTransition

variable {δ t ε σ r : ℝ}

/-- The lower speed constraint changes the shooting equation to the
positive part of the perturbed rate. -/
def directed (δ σ t u : ℝ) := max (flow δ σ t u) 0

theorem directed_cont (hd : 0 < δ) (σ : ℝ) {z : ℝ → ℝ} (hz : Continuous z) :
    Continuous (fun t => directed δ σ t (z t)) :=
  (flow_cont hd σ hz).max continuous_const

theorem directed_picard (hd : δ ∈ Ioc (0:ℝ) (1/4)) (σ : ℝ) :
    IsPicardLindelof (directed δ σ) 0 0 1 0 (Trigger.gain δ).toNNReal (1+|σ|) (1+|σ|) where
  ht₀ := left_mem_Icc.mpr zero_le_one
  hR := by positivity
  lipschitz _ ht := ((flow_lipschitz hd.1 σ ht).max_const 0).lipschitzOnWith
  cont x _ := (directed_cont hd.1 σ (z:=fun _ => x) continuous_const).continuousOn
  norm_le _ ht x _ := by
    have k := flow_bound hd σ ht x
    rw [Real.norm_eq_abs] at k
    rw [directed,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans k) (by positivity)
  C_mul_le_R := by simp

def posCenter (δ σ : ℝ) : ℝ → ℝ :=
  if hd : δ ∈ Ioc (0:ℝ) (1/4) then
    Classical.choose (exists_ode (directed_picard hd σ) (directed_cont hd.1 σ)) else 0

theorem pos_law (hd : δ ∈ Ioc (0:ℝ) (1/4)) (σ : ℝ) :
    ODE (directed δ σ) (posCenter δ σ) := by
  rw [posCenter,dif_pos hd]
  exact Classical.choose_spec (exists_ode (directed_picard hd σ) (directed_cont hd.1 σ))

theorem pos_flow_order (hd : 0 < δ) {x y b : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (h : y ≤ x) (hb : 0 ≤ b) (he : σ-r ≤ b) :
    directed δ σ t x - directed δ r t y ≤ Trigger.gain δ*(x-y)+b := by
  apply le_trans (max_sub_max_le_max _ _ _ _)
  exact max_le (flow_order hd ht h he)
    ((sub_self (0:ℝ)).trans_le (add_nonneg
      (mul_nonneg (Trigger.gain_nonneg δ) (sub_nonneg.mpr h)) hb))

theorem pos_order (hd : δ ∈ Ioc (0:ℝ) (1/4)) {y g : ℝ → ℝ}
    (d : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt y (g s) s) (h0 : y 0 = 0)
    (h : ∀ s ∈ Icc (0:ℝ) 1, directed δ σ s (y s) ≤ g s)
    (ht : t ∈ Icc (0:ℝ) 1) : posCenter δ σ t ≤ y t := by
  have l := pos_law hd σ
  apply sub_nonpos.mp
  refine no_cross (f:=fun s => posCenter δ σ s - y s) (Trigger.gain_nonneg δ)
    (fun s hs => (l.rate _ hs).sub (d _ hs)) (by simp [l.zero,h0]) ?_ ht
  intro s hs k
  exact (sub_le_sub_left (h _ hs) _).trans
    ((pos_flow_order hd.1 hs (sub_pos.mp k).le le_rfl (sub_self σ).le).trans_eq (add_zero _))

theorem pos_sensitivity (hd : δ ∈ Ioc (0:ℝ) (1/4)) (σ r : ℝ) :
    posCenter δ σ 1 - posCenter δ r 1 ≤ Real.exp (Trigger.gain δ)*|σ-r| := by
  have l := pos_law hd σ
  have m := pos_law hd r
  have a := abs_nonneg (σ-r)
  have k := compare (f := fun s => posCenter δ σ s-posCenter δ r s) (Trigger.gain_nonneg δ) a
    (fun s hs => (l.rate _ hs).sub (m.rate _ hs)) (by simp [l.zero,m.zero])
    (fun _ hs he => pos_flow_order hd.1 hs (sub_pos.mp he).le a (le_abs_self _)) end_time
  simpa only [mul_one] using k

def posEnd (δ σ : ℝ) := posCenter δ σ 1

theorem pos_cont (hd : δ ∈ Ioc (0:ℝ) (1/4)) : Continuous (posEnd δ) := by
  have k : LipschitzWith (Real.exp (Trigger.gain δ)).toNNReal (posEnd δ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (Real.exp_pos _).le,abs_sub_le_iff]
    refine ⟨pos_sensitivity hd x y,?_⟩
    rw [abs_sub_comm]
    exact pos_sensitivity hd y x
  exact k.continuous

theorem pos_mono (hd : δ ∈ Ioc (0:ℝ) (1/4)) (σ : ℝ) :
    MonotoneOn (posCenter δ σ) (Icc (0:ℝ) 1) := by
  have l := pos_law hd σ
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun t ht => (l.rate _ ht).continuousAt.continuousWithinAt)
    (fun t ht => (l.rate _ (interior_subset ht)).hasDerivWithinAt)
    (fun _ _ => le_max_right _ _)

theorem pos_nonneg (hd : δ ∈ Ioc (0:ℝ) (1/4)) (σ : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ posCenter δ σ t :=
  (pos_law hd σ).zero.symm.trans_le
    (pos_mono hd σ (left_mem_Icc.mpr zero_le_one) ht ht.1)

theorem pos_upper (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε)
    (ht : t ∈ Icc (0:ℝ) 1) : posCenter δ ε t = center δ ε t := by
  have d (s) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt (posCenter δ ε) (flow δ ε s (posCenter δ ε s)) s := by
    refine ((pos_law hd ε).rate s hs).congr_deriv (max_eq_left ?_)
    exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two (speed_range hs).1)
      (shape_range hd _).1) he
  exact law_unique hd.1 (σ:=ε) ⟨(pos_law hd ε).smooth,(pos_law hd ε).zero,d⟩
    (central hd ε) ht

end Positive

section Stop

open TransportBound TransportScale TransportTransition

variable {δ t ε σ r : ℝ}

variable {b U Q : ℝ}

theorem centre_level (b U Q : ℝ) : level b U Q (Trigger.terminal U Q) = 1 := by
  rw [level,Trigger.beta_center b U Q rfl rfl rfl rfl]
  norm_num

theorem centre_path (b U Q δ : ℝ) : Trigger.path b U Q δ (Trigger.terminal U Q) = terminal δ :=
  Trigger.path_center b U Q δ rfl rfl rfl rfl

theorem centre_speed (b U Q t : ℝ) :
    Trigger.speed b U Q (arc b U (Trigger.terminal U Q) t) = speed t := by
  rw [speed_level,arc_time,show level b U Q (arc b U (Trigger.terminal U Q) t) =
    level b U Q (Trigger.terminal U Q) by rw [level,arc,Trigger.beta_along]; rfl,
    centre_level,one_mul]

theorem peak_level (b U Q : ℝ) : level b U Q (Trigger.peak U Q) = 1 := by
  norm_num [level,Trigger.beta,Trigger.peak_label,Trigger.gate]

theorem maximum_speed : speed (Real.sqrt 3/3) = 3*Real.sqrt 3/32 := by
  have h := Trigger.peak_speed 0 0 0
  rw [speed_level,peak_level,one_mul] at h
  exact h

theorem directed_zero (hd : 0 < δ) (ε t : ℝ) :
    directed δ (-ε) t 0 = max (2*speed t*δ-ε) 0 := by
  rw [directed,flow,Trigger.shape,Trigger.cut_active (by norm_num),Trigger.root,
    Trigger.active,max_self,min_eq_right zero_le_one,add_zero,Real.sqrt_sq hd.le,mul_one,
    sub_eq_add_neg]

theorem pos_stopped (hd : δ ∈ Ioc (0:ℝ) (1/4)) :
    posEnd δ (-ε) = 0 ↔ 3*Real.sqrt 3/16*δ ≤ ε := by
  constructor
  · intro e
    have q (s) (hs : s ∈ Icc (0:ℝ) 1) : posCenter δ (-ε) s = 0 :=
      ((pos_mono hd (-ε) hs end_time hs.2).trans_eq e).antisymm (pos_nonneg hd (-ε) hs)
    have k : Real.sqrt 3/3 ∈ Icc (0:ℝ) 1 := (Trigger.peak_mem 0 0 0).1
    have den := uniqueDiffOn_Icc (show (0:ℝ) < 1 from zero_lt_one) _ k
    have n := ((pos_law hd (-ε)).rate _ k).hasDerivWithinAt.derivWithin den
    have j := ((hasDerivAt_const (Real.sqrt 3/3) (0:ℝ)).hasDerivWithinAt.congr
      q (q _ k)).derivWithin den
    rw [j,q _ k,directed_zero hd.1,maximum_speed] at n
    linarith only [(le_max_left _ _).trans_eq n.symm]
  intro e
  have k : posCenter δ (-ε) 1 ≤ (fun _ => (0:ℝ)) 1 := by
    refine pos_order hd (g:=fun _ => 0) (fun s _ => hasDerivAt_const _ _) rfl ?_ end_time
    intro t _
    rw [directed_zero hd.1]
    apply max_le _ le_rfl
    have h := Trigger.speed_sharp 0 0 0 (arc 0 0 (Trigger.terminal 0 0) t)
    rw [centre_speed] at h
    linarith only [e,mul_le_mul_of_nonneg_right ((le_abs_self _).trans h) hd.1.le]
  exact k.antisymm (pos_nonneg hd _ end_time)

end Stop

section Shooting

open TransportBound TransportScale TransportTransition

variable {δ t ε σ r : ℝ}

variable {y f : ℝ → ℝ}

/-- A scalar test on the central material line. No sign or range
assumption on y or its defect is imposed beyond the tolerance. -/
structure Trial (δ ε : ℝ) (y f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 y
  zero : y 0 = 0
  trace : Trace δ 1 speed y f
  bound : ∀ s ∈ Icc (0:ℝ) 1, |f s| ≤ ε

structure DirectedTrial (δ ε : ℝ) (y f : ℝ → ℝ) : Prop extends Trial δ ε y f where
  inc : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ flow δ (f s) s (y s)

theorem shoot (hd : δ ∈ Ioc (0:ℝ) (1/4)) (hs : σ ∈ Icc (-ε) ε) :
    Trial δ ε (center δ σ) (fun _ => σ) :=
  ⟨(central hd σ).smooth,(central hd σ).zero,(central hd σ).rate,fun _ _ => abs_le.mpr hs⟩

def posDefect (δ σ t : ℝ) :=
  directed δ σ t (posCenter δ σ t) - flow δ 0 t (posCenter δ σ t)

theorem shoot_pos (hd : δ ∈ Ioc (0:ℝ) (1/4)) (hs : σ ∈ Icc (-ε) ε) :
    DirectedTrial δ ε (posCenter δ σ) (posDefect δ σ) := by
  have l := pos_law hd σ
  have e (s : ℝ) : flow δ (posDefect δ σ s) s (posCenter δ σ s) =
      directed δ σ s (posCenter δ σ s) := by
    rw [flow,posDefect,flow]
    ring
  refine ⟨⟨l.smooth,l.zero,fun t ht => (l.rate t ht).congr_deriv (e t).symm,?_⟩,
    fun s _ => by rw [e]; exact le_max_right _ _⟩
  intro s hs₁
  have a := mul_nonneg (mul_nonneg zero_le_two (speed_range hs₁).1)
    (shape_range hd (posCenter δ σ s)).1
  rw [posDefect,directed,flow,flow,add_zero,← max_sub_sub_right,add_sub_cancel_left]
  have h := (abs_nonneg _).trans (abs_le.mpr hs)
  exact abs_le.mpr ⟨hs.1.trans (le_max_left _ _),max_le hs.2 (by linarith only [a,h])⟩

namespace Trial

variable (p : Trial δ ε y f)
include p

theorem tol : 0 ≤ ε := (abs_nonneg _).trans (p.bound 1 end_time)

theorem range (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ht : t ∈ Icc (0:ℝ) 1) :
    y t ∈ Icc (center δ (-ε) t) (center δ ε t) := by
  have a := central hd (-ε)
  have b := central hd ε
  exact ⟨order hd.1 (f:=fun _ => -ε) (g:=f) a.rate p.trace (a.zero.trans p.zero.symm).le
      (fun s hs => (abs_le.mp (p.bound _ hs)).1) ht,
    order hd.1 (f:=f) (g:=fun _ => ε) p.trace b.rate (p.zero.trans b.zero.symm).le
      (fun s hs => (abs_le.mp (p.bound _ hs)).2) ht⟩

theorem cap (hd : δ ∈ Ioc (0:ℝ) (1/4)) (h : Active δ ε)
    (ht : t ∈ Icc (0:ℝ) 1) : y t ≤ 1/4 :=
  (p.range hd ht).2.trans ((center_le hd p.tol le_rfl ht).trans h)

end Trial

namespace DirectedTrial

variable (p : DirectedTrial δ ε y f)
include p

theorem range (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ht : t ∈ Icc (0:ℝ) 1) :
    y t ∈ Icc (posCenter δ (-ε) t) (center δ ε t) := by
  refine ⟨pos_order hd (g:=fun s => flow δ (f s) s (y s)) p.trace p.zero ?_ ht,
    (p.toTrial.range hd ht).2⟩
  intro s hs
  exact max_le (add_le_add_left (abs_le.mp (p.bound s hs)).1 _) (p.inc s hs)

end DirectedTrial

end Shooting

section Embed

open TransportBound TransportScale TransportTransition

variable {δ t ε σ r : ℝ}

variable {y f : ℝ → ℝ}

variable {b U Q α z : ℝ} {x : X}

theorem phase_c1 (hd : 0 < δ) : ContDiff ℝ 1 (phase δ) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun s => (phase_rate hd s).differentiableAt,?_⟩
  rw [show deriv (phase δ) = (fun s => (TransportBound.slope δ (phase δ s))⁻¹)
    from funext fun s => (phase_rate hd s).deriv]
  exact (continuous_const.mul (continuous_const.add
    ((phase_cont hd).max continuous_const))).inv₀ (fun _ => (slope_pos hd _).ne')

def weight (δ α z : ℝ) :=
  α * TransportBound.slope δ (α*z) / TransportBound.slope δ z

theorem weight_range (hd : 0 < δ) (ha : α ∈ Icc (0:ℝ) 1) (z : ℝ) :
    weight δ α z ∈ Icc (0:ℝ) 1 := by
  have k := slope_pos hd z
  have m := slope_pos hd (α*z)
  refine ⟨div_nonneg (mul_nonneg ha.1 m.le) k.le,
    (div_le_one k).mpr ((mul_le_of_le_one_left m.le ha.2).trans ?_)⟩
  rcases le_total 0 z with h|h
  · exact slope_mono δ (mul_le_of_le_one_left h ha.2)
  rw [TransportBound.slope,TransportBound.slope,max_eq_right h,
    max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha.1 h)]

theorem lift_scale (hd : 0 < δ) (ha : α ∈ Icc (0:ℝ) 1) (hz : z ≤ 1/4) :
    lift δ (α * phase δ z) ≤ 1/4 := by
  rcases le_total 0 (phase δ z) with h|h
  · exact ((lift_strict hd).monotone (mul_le_of_le_one_left h ha.2)).trans
      ((lift_phase hd z).trans_le hz)
  exact ((lift_strict hd).monotone (mul_nonpos_of_nonneg_of_nonpos ha.1 h)).trans
    ((lift_zero _).trans_le (by norm_num))

/-- Multiplying the phase by the material label factor preserves the
bound on the defect and the sign of the material rate. -/
def embed (b U Q δ : ℝ) (y : ℝ → ℝ) :=
  lift δ ∘ carried b U Q (phase δ ∘ y)

theorem embed_value (b U Q δ : ℝ) (y : ℝ → ℝ) (x : X) :
    embed b U Q δ y x = lift δ (level b U Q x * phase δ (y (x 0))) := rfl

theorem embed_cont (b U Q : ℝ) (hd : 0 < δ) (hy : ContDiff ℝ 1 y) :
    ContDiff ℝ 1 (embed b U Q δ y) :=
  (lift_c1 δ).comp (carried_c1 b U Q ((phase_c1 hd).comp hy))

theorem embed_end (b U Q : ℝ) (hd : 0 < δ) (y : ℝ → ℝ) :
    embed b U Q δ y (Trigger.terminal U Q) = y 1 := by
  rw [embed_value,centre_level,one_mul,lift_phase hd]
  rfl

theorem embed_zero (b U Q δ : ℝ) (hy : y 0 = 0) (hx : x 0 = 0) :
    embed b U Q δ y x = 0 := by rw [embed_value,hx,hy,phase_zero,mul_zero,lift_zero]

theorem embed_wall (δ : ℝ) (y : ℝ → ℝ) (hx : Trigger.wall b U Q x) :
    embed b U Q δ y x = 0 := by
  rw [embed_value,level,Trigger.beta_wall b U Q hx,mul_zero,zero_mul,lift_zero]

theorem embed_rate (b U Q : ℝ) (hd : 0 < δ) (p : Trial δ ε y f)
    (hx : x 0 ∈ Icc (0:ℝ) 1) : Carrier.rate b U (embed b U Q δ y) x =
      weight δ (level b U Q x) (phase δ (y (x 0))) * flow δ (f (x 0)) (x 0) (y (x 0)) := by
  have k := arc_value b U (embed_cont b U Q hd p.smooth) x (x 0)
  have e : embed b U Q δ y ∘ arc b U x =
      fun s => lift δ (level b U Q x * phase δ (y s)) := by
    funext s
    rw [Function.comp_apply,embed_value,arc_time,level,arc,Trigger.beta_along]
    rfl
  rw [e,arc_here] at k
  have d := (phase_deriv hd (p.trace _ hx)).const_mul (level b U Q x)
  refine k.unique (((lift_rate δ _).comp _ d).congr_deriv ?_)
  rw [weight,flow]
  ring

theorem embed_input (b U Q : ℝ) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (k : y (x 0) ≤ 1/4) : input b U Q δ (embed b U Q δ y) x =
      weight δ (level b U Q x) (phase δ (y (x 0))) * flow δ 0 (x 0) (y (x 0)) := by
  have m := active_slope hd.1 (lift_scale hd.1 (level_range b U Q x) k)
  have q := shape_slope hd.1 (y (x 0))
  rw [Trigger.cut_active k,mul_one] at q
  rw [input_eq,speed_level,embed_value,weight,flow,add_zero,
    show 2*(level b U Q x*speed (x 0))*Trigger.shape δ
      (lift δ (level b U Q x*phase δ (y (x 0)))) =
      level b U Q x*speed (x 0)*(2*Trigger.shape δ
        (lift δ (level b U Q x*phase δ (y (x 0))))) by ring,m,
    show 2*speed (x 0)*Trigger.shape δ (y (x 0)) =
      speed (x 0)*(2*Trigger.shape δ (y (x 0))) by ring,q]
  have d := (slope_pos hd.1 (phase δ (y (x 0)))).ne'
  field_simp
  ring

end Embed

section Cutoff

open TransportBound TransportScale TransportTransition

variable {δ t ε σ r : ℝ}

variable {y f : ℝ → ℝ}

variable {b U Q α z : ℝ} {x : X}

theorem shape_bound (hd : δ ∈ Ioc (0:ℝ) (1/4)) (z : ℝ) :
    Trigger.shape δ z ≤ 9/16 := by
  have k := pow_le_pow_left₀ hd.1.le hd.2 2
  rw [Trigger.shape]
  rcases le_total z (1/4) with h|h
  · rw [Trigger.cut_active h,mul_one,Trigger.root]
    have e := (min_le_right (1:ℝ) (max z 0)).trans (max_le h (by norm_num))
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by unfold Trigger.active; linarith only [k,e]⟩
  rcases le_total (1/2) z with q|q
  · rw [Trigger.cut_stopped q,mul_zero]
    norm_num
  have u : Trigger.root δ z ≤ z+5/16 := by
    rw [Trigger.root,Trigger.active,max_eq_left (by linarith only [h]),
      min_eq_right (by linarith only [q])]
    exact Real.sqrt_le_iff.mpr
      ⟨by linarith only [h],by linarith only [k,sq_nonneg (z-3/16)]⟩
  apply le_trans (mul_le_mul_of_nonneg_right u (Trigger.cut_bin _).1)
  rw [Trigger.cut,max_eq_right (by linarith only [q]),min_eq_right (by linarith only [h])]
  linarith only [sq_nonneg (z-1/4),h]

theorem center_bound (hd : δ ∈ Ioc (0:ℝ) (1/4)) (σ : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    center δ σ t ≤ 9/64+σ*t := by
  have i : Icc 0 t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right ht.2
  have d (s) (hs : s ∈ Icc 0 t) :=
    (((amplitude_rate s).const_mul (9/8)).add ((hasDerivAt_id' s).const_mul σ)).sub
      ((central hd σ).rate s (i hs))
  have k : 0 ≤ 9/8*amplitude t+σ*t - center δ σ t := by
    refine barrier (f:=fun s => 9/8*amplitude s+σ*s - center δ σ s) ht.1 d
      (by simp [amplitude_zero,(central hd σ).zero]) ?_
    intro s hs _
    rw [flow]
    linarith only [mul_le_mul_of_nonneg_left (shape_bound hd (center δ σ s))
      (speed_range (i hs)).1]
  linarith only [k,amplitude_small ht]

theorem active_seven (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : ε ≤ 7/64) : Active δ ε := by
  have k := center_bound hd ε end_time
  unfold Active endValue
  linarith only [k,he]

theorem high_forcing (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ht : t ∈ Icc (0:ℝ) 1)
    (h : 1/4 < center δ σ t) : 7/64 < σ := by
  have e : 7/64 < σ*t := by linarith only [h,center_bound hd σ ht]
  have g : 0 < σ := pos_of_mul_pos_left (lt_trans (by norm_num) e) ht.1
  exact e.trans_le (mul_le_of_le_one_right g.le ht.2)

theorem weight_lower (hd : 0 < δ) (ha : α ∈ Icc (0:ℝ) 1) (z : ℝ) :
    α^2 ≤ weight δ α z := by
  have k : α * TransportBound.slope δ z ≤ TransportBound.slope δ (α*z) := by
    have r := mul_le_of_le_one_left hd.le ha.2
    rw [TransportBound.slope,TransportBound.slope]
    rcases le_total 0 z with h|h
    · rw [max_eq_left h,max_eq_left (mul_nonneg ha.1 h)]
      linarith only [r]
    rw [max_eq_right h,max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha.1 h)]
    linarith only [r]
  rw [weight,le_div_iff₀ (slope_pos hd _),pow_two,mul_assoc]
  exact mul_le_mul_of_nonneg_left k ha.1

theorem input_scaled (b U Q : ℝ) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (y : ℝ → ℝ) (x : X) : input b U Q δ (embed b U Q δ y) x ≤
      (1+weight δ (level b U Q x) (phase δ (y (x 0)))) * (7/64) := by
  rw [input_eq]
  let a := level b U Q x
  have d := level_range b U Q x
  have h := (le_abs_self _).trans
    (Trigger.speed_sharp 0 0 0 (arc 0 0 (Trigger.terminal 0 0) (x 0)))
  rw [centre_speed] at h
  have h₁ : Trigger.speed b U Q x ≤ a*(3/16) := by
    rw [speed_level]
    have q : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    exact mul_le_mul_of_nonneg_left (by linarith only [h,q]) d.1
  have e := mul_le_mul h₁ (shape_bound hd (embed b U Q δ y x)) (shape_range hd _).1
    (mul_nonneg d.1 (by norm_num))
  have k := weight_lower hd.1 d (phase δ (y (x 0)))
  unfold a at e
  linarith only [e,k,sq_nonneg (level b U Q x-1),d.1]

end Cutoff

section Defect

open TransportBound TransportScale TransportTransition

variable {δ t ε σ r : ℝ}

variable {y f : ℝ → ℝ}

variable {b U Q α z : ℝ} {x : X}

theorem embed_input_le (b U Q : ℝ) (hd : 0 < δ) (y : ℝ → ℝ)
    (hx : x 0 ∈ Icc (0:ℝ) 1) :
    weight δ (level b U Q x) (phase δ (y (x 0))) * flow δ 0 (x 0) (y (x 0)) ≤
      input b U Q δ (embed b U Q δ y) x := by
  let a := level b U Q x
  let z := phase δ (y (x 0))
  have ha := level_range b U Q x
  have c : Trigger.cut (y (x 0)) ≤ Trigger.cut (lift δ (a*z)) := by
    rcases le_total 0 z with h|h
    · exact (Trigger.cut_step (((lift_strict hd).monotone
        (mul_le_of_le_one_left h ha.2)).trans_eq (lift_phase hd _))).1
    have k := ((lift_strict hd).monotone (mul_nonpos_of_nonneg_of_nonpos ha.1 h)).trans_eq
      (lift_zero _)
    rw [Trigger.cut_active (k.trans (by norm_num))]
    exact (Trigger.cut_bin _).2
  have d := (slope_pos hd z).ne'
  rw [input_eq,embed_value,speed_level,weight,flow,add_zero]
  change a * TransportBound.slope δ (a*z) / TransportBound.slope δ z *
    (2*speed (x 0)*Trigger.shape δ (y (x 0))) ≤
    2*(a * speed (x 0))*Trigger.shape δ (lift δ (a*z))
  have k := shape_slope hd (y (x 0))
  have m := shape_slope hd (lift δ (a*z))
  rw [phase_lift hd] at m
  rw [show 2*speed (x 0)*Trigger.shape δ (y (x 0)) =
        speed (x 0)*(2*Trigger.shape δ (y (x 0))) by ring,k,
      show 2*(a*speed (x 0))*Trigger.shape δ (lift δ (a*z)) =
        a*speed (x 0)*(2*Trigger.shape δ (lift δ (a*z))) by ring,m]
  have r := mul_le_mul_of_nonneg_left c (mul_nonneg (mul_nonneg ha.1 (speed_range hx).1)
    (slope_pos hd (a*z)).le)
  apply le_trans _ (r.trans_eq (mul_assoc _ _ _))
  apply le_of_eq
  change a * TransportBound.slope δ (a*z) / TransportBound.slope δ z *
    (speed (x 0)*(TransportBound.slope δ z * Trigger.cut (y (x 0)))) =
      a*speed (x 0)*TransportBound.slope δ (a*z)*Trigger.cut (y (x 0))
  field_simp
  ring

theorem embed_residual (b U Q : ℝ) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (p : Trial δ ε y f) (hx : x 0 ∈ Icc (0:ℝ) 1) (k : y (x 0) ≤ 1/4) :
    |defect b U Q δ (embed b U Q δ y) x| ≤ ε := by
  have a := weight_range hd.1 (level_range b U Q x) (phase δ (y (x 0)))
  rw [TransportBound.defect,Pi.sub_apply,embed_rate b U Q hd.1 p hx,
    embed_input b U Q hd k,← mul_sub,flow,flow,add_zero,add_sub_cancel_left,abs_mul,
    abs_of_nonneg a.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) a.2).trans (p.bound _ hx)

theorem shoot_residual (b U Q : ℝ) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (hs : σ ∈ Icc (-ε) ε) (hx : x 0 ∈ Icc (0:ℝ) 1) :
    |defect b U Q δ (embed b U Q δ (center δ σ)) x| ≤ ε := by
  have p := shoot hd hs
  rcases le_or_gt (center δ σ (x 0)) (1/4) with k|k
  · exact embed_residual b U Q hd p hx k
  have e := (high_forcing hd hx k).le
  have a := weight_range hd.1 (level_range b U Q x) (phase δ (center δ σ (x 0)))
  rw [TransportBound.defect,Pi.sub_apply,embed_rate b U Q hd.1 p hx]
  apply abs_le.mpr
  constructor
  · have g := mul_nonneg (mul_nonneg zero_le_two (speed_range hx).1)
      (shape_range hd (center δ σ (x 0))).1
    have j := mul_le_mul_of_nonneg_left g a.1
    have m := mul_le_mul_of_nonneg_left e a.1
    rw [flow]
    linarith only [j,m,e,hs.2,input_scaled b U Q hd (center δ σ) x]
  have j := embed_input_le b U Q hd.1 (center δ σ) hx
  have u := mul_le_of_le_one_left (show 0 ≤ σ by linarith only [e]) a.2
  rw [flow] at j ⊢
  linarith only [j,u,hs.2]

end Defect

section Realization

open TransportBound TransportScale TransportTransition

variable {δ t ε σ r : ℝ}

variable {y f : ℝ → ℝ}

variable {b U Q α z : ℝ} {x : X}

open MeasureTheory

variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I] [DecidableEq I]
  {p : Flow C E I} {l h : I} {w : Scalar} {R : ℝ}

/-- Every original row on every cell in the material tube is tested. -/
def admissible (p : Flow C E I) (l h : I) (b U Q δ ε : ℝ) (w : Scalar) :=
  RowsOn (Carrier.shift p l h w (input b U Q δ w)) (Trigger.tube b U Q) ε

def rawReach (p : Flow C E I) (l h : I) (b U Q δ ε : ℝ) : Set ℝ :=
  {z | ∃ w : Scalar, ContDiff ℝ 1 w ∧
    (∀ x ∈ Trigger.tube b U Q, x 0 = 0 → w x = 0) ∧
    admissible p l h b U Q δ ε w ∧ w (Trigger.terminal U Q) = z}

def fixedReach (p : Flow C E I) (l h : I) (b U Q δ ε : ℝ) : Set ℝ :=
  {z | ∃ w : Scalar, ContDiff ℝ 1 w ∧ (∀ x : X, x 0 = 0 → w x = 0) ∧
    (∀ x, Trigger.wall b U Q x → w x = 0) ∧
    admissible p l h b U Q δ ε w ∧ w (Trigger.terminal U Q) = z}

def forwardReach (p : Flow C E I) (l h : I) (b U Q δ ε : ℝ) : Set ℝ :=
  {z | ∃ w : Scalar, Forward b U Q w ∧
    admissible p l h b U Q δ ε w ∧ w (Trigger.terminal U Q) = z}

theorem read_trial (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hw : ContDiff ℝ 1 w) (hi : ∀ x ∈ Trigger.tube b U Q, x 0 = 0 → w x = 0)
    (hr : admissible p l h b U Q δ ε w) :
    Trial δ ε (w ∘ arc b U (Trigger.terminal U Q))
      (defect b U Q δ w ∘ arc b U (Trigger.terminal U Q)) := by
  have m := Trigger.terminal_mem b U Q
  have a : ContDiff ℝ 1 (arc b U (Trigger.terminal U Q)) :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
  have k := (tube_rows d hp hw _ (input_cont _ _ _ _ hw.continuous) hz).mp hr
  refine ⟨hw.comp a,hi _ (TransportLimit.inside m (left_mem_Icc.mpr zero_le_one))
    (arc_time _ _ _ _),?_,fun _ hs => k _ (TransportLimit.inside m hs)⟩
  have g := arc_trace b U Q δ 1 hw (Trigger.terminal U Q)
  rw [show Trigger.speed b U Q ∘ arc b U (Trigger.terminal U Q) = speed
    from funext (centre_speed b U Q)] at g
  exact g

theorem read_directed (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hw : Forward b U Q w) (hr : admissible p l h b U Q δ ε w) :
    DirectedTrial δ ε (w ∘ arc b U (Trigger.terminal U Q))
      (defect b U Q δ w ∘ arc b U (Trigger.terminal U Q)) := by
  have k := read_trial d hp hz hw.smooth (fun x _ => hw.zero x) hr
  refine ⟨k,?_⟩
  intro t ht
  exact (hw.inc _ (TransportLimit.inside (Trigger.terminal_mem b U Q) ht)).trans_eq
    ((k.trace t ht).unique (arc_value b U hw.smooth (Trigger.terminal U Q) t)).symm

theorem shoot_wall (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (hs : σ ∈ Icc (-ε) ε) :
    endValue δ σ ∈ fixedReach p l h b U Q δ ε := by
  have y := shoot hd hs
  have k := embed_cont b U Q hd.1 y.smooth
  exact ⟨embed b U Q δ (center δ σ), k,fun _ => embed_zero b U Q δ y.zero,
    fun _ => embed_wall _ _, (tube_rows d hp k _
      (input_cont b U Q δ k.continuous) hz).mpr
        (fun _ hx => shoot_residual b U Q hd hs hx.1),embed_end b U Q hd.1 _⟩

theorem shoot_forward (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (hs : σ ∈ Icc (-ε) ε) (hc : posEnd δ σ ≤ 1/4) :
    posEnd δ σ ∈ forwardReach p l h b U Q δ ε := by
  have y := shoot_pos hd hs
  have k := embed_cont b U Q hd.1 y.smooth
  have u (s) (h : s ∈ Icc (0:ℝ) 1) : posCenter δ σ s ≤ 1/4 :=
    (pos_mono hd σ h end_time h.2).trans hc
  refine ⟨embed b U Q δ (posCenter δ σ),⟨k,fun _ => embed_zero b U Q δ y.zero,
    fun _ => embed_wall _ _,?_,?_⟩,(tube_rows d hp k _
      (input_cont b U Q δ k.continuous) hz).mpr (fun _ hx =>
        embed_residual b U Q hd y.toTrial hx.1 (u _ hx.1)),embed_end b U Q hd.1 _⟩
  · intro x hx
    have g := (phase_zero δ).symm.trans_le
      ((phase_strict hd.1).monotone (pos_nonneg hd σ hx.1))
    exact ⟨(lift_zero _).symm.trans_le
      ((lift_strict hd.1).monotone (mul_nonneg (level_range b U Q x).1 g)),
      lift_scale hd.1 (level_range b U Q x) (u _ hx.1)⟩
  intro x hx
  rw [embed_rate b U Q hd.1 y.toTrial hx.1]
  exact mul_nonneg (weight_range hd.1 (level_range _ _ _ _) _).1 (y.inc _ hx.1)

end Realization

section Intervals

open TransportBound TransportScale TransportTransition

variable {δ t ε σ r : ℝ}

variable {y f : ℝ → ℝ}

variable {b U Q α z : ℝ} {x : X}

open MeasureTheory

variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I] [DecidableEq I]
  {p : Flow C E I} {l h : I} {w : Scalar} {R : ℝ}

theorem arc_end (b U Q : ℝ) :
    arc b U (Trigger.terminal U Q) 1 = Trigger.terminal U Q :=
  arc_here _ _ _

theorem terminal_raw (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) :
    terminal δ ∈ Icc (endValue δ (-ε)) (endValue δ ε) := by
  rw [← end_zero hd]
  exact (shoot hd (show (0:ℝ) ∈ Icc (-ε) ε from ⟨neg_nonpos.mpr he,he⟩)).range hd end_time

theorem terminal_forward (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) :
    terminal δ ∈ Icc (posEnd δ (-ε)) (min (1/4) (endValue δ ε)) := by
  have d := (shoot_pos hd (show (0:ℝ) ∈ Icc (-ε) ε from
    ⟨neg_nonpos.mpr he,he⟩)).range hd end_time
  rw [pos_upper hd le_rfl end_time,center_zero hd end_time,exact_one] at d
  exact ⟨d.1,le_min ((exact_one δ).symm.trans_le (exact_small hd end_time)) d.2⟩

omit [Fintype C] in
theorem fixed_subset : fixedReach p l h b U Q δ ε ⊆ rawReach p l h b U Q δ ε := by
  rintro _ ⟨w,hw,hi,_,hr,rfl⟩
  exact ⟨w,hw,fun x _ => hi x,hr,rfl⟩

/-- The central terminal values attained with or without a prescribed
zero material wall coincide, for every nonnegative tolerance. -/
theorem raw_interval (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) :
    rawReach p l h b U Q δ ε = Icc (endValue δ (-ε)) (endValue δ ε) ∧
    fixedReach p l h b U Q δ ε = Icc (endValue δ (-ε)) (endValue δ ε) := by
  have a : rawReach p l h b U Q δ ε ⊆ Icc (endValue δ (-ε)) (endValue δ ε) := by
    rintro _ ⟨w,hw,hi,hr,rfl⟩
    have k := (read_trial d hp hz hw hi hr).range hd end_time
    rwa [Function.comp_apply,arc_end] at k
  have k : Icc (endValue δ (-ε)) (endValue δ ε) ⊆ fixedReach p l h b U Q δ ε := by
    intro z h
    obtain ⟨s,hs,rfl⟩ := intermediate_value_Icc (neg_le_self he)
      (end_cont hd).continuousOn h
    exact shoot_wall d hp hz hd hs
  exact ⟨a.antisymm (k.trans fixed_subset),(fixed_subset.trans a).antisymm k⟩

/-- Exact attainable interval with nonnegative rate, wall and range
constraints. The cap and the stopped lower endpoint are both attained. -/
theorem forward_interval (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) :
    forwardReach p l h b U Q δ ε =
      Icc (posEnd δ (-ε)) (min (1/4) (endValue δ ε)) := by
  apply Subset.antisymm
  · rintro _ ⟨w,hw,hr,rfl⟩
    have k := (read_directed d hp hz hw hr).range hd end_time
    rw [Function.comp_apply,arc_end] at k
    exact ⟨k.1,le_min (hw.range _ (Trigger.terminal_mem b U Q)).2 k.2⟩
  intro z h
  have k : z ∈ Icc (posEnd δ (-ε)) (posEnd δ ε) :=
    ⟨h.1,((le_min_iff.mp h.2).2).trans_eq (pos_upper hd he end_time).symm⟩
  obtain ⟨s,hs,e⟩ := intermediate_value_Icc (neg_le_self he)
    (pos_cont hd).continuousOn k
  exact e ▸ shoot_forward d hp hz hd hs (e.trans_le (le_min_iff.mp h.2).1)

theorem stopped_iff (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) :
    0 ∈ forwardReach p l h b U Q δ ε ↔ 3*Real.sqrt 3/16*δ ≤ ε := by
  rw [forward_interval d hp hz hd he,mem_Icc,← pos_stopped hd]
  exact ⟨fun k => k.1.antisymm (pos_nonneg hd _ end_time),
    fun h => ⟨h.le,h.symm.trans_le
      ((terminal_forward hd he).1.trans (terminal_forward hd he).2)⟩⟩

theorem signed_floor_iff (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) :
    δ/4-ε ∈ rawReach p l h b U Q δ ε ↔ δ/4 ≤ ε := by
  rw [(raw_interval d hp hz hd he).1,mem_Icc,← floor_iff hd he]
  have k := floor_mono hd he (left_mem_Icc.mpr zero_le_one) end_time zero_le_one
  dsimp only at k
  rw [(central hd _).zero,floor_zero,floor_one,sub_zero] at k
  exact ⟨fun h => h.1.antisymm (sub_nonneg.mp k),
    fun h => ⟨h.le,h.symm.trans_le ((terminal_raw hd he).1.trans (terminal_raw hd he).2)⟩⟩

end Intervals

section Radii

open TransportBound TransportScale TransportTransition

variable {δ t ε σ r : ℝ}

variable {y f : ℝ → ℝ}

variable {b U Q α z : ℝ} {x : X}

open MeasureTheory

variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I] [DecidableEq I]
  {p : Flow C E I} {l h : I} {w : Scalar} {R : ℝ}

omit [Fintype C] in
theorem raw_member (hr : Control p l h b U Q δ ε R)
    (k : z ∈ rawReach p l h b U Q δ ε) : |z-terminal δ| ≤ R := by
  obtain ⟨w,hw,hi,hg,rfl⟩ := k
  have a := hr w hw hi hg
  have c := (hw.continuous.sub (Trigger.path_c1 b U Q δ).continuous).abs
  have m := (Trigger.tube_ae b U Q c R).mp a _ (Trigger.terminal_mem b U Q)
  rwa [centre_path] at m

omit [Fintype C] in
theorem forward_member (hr : Constrained p l h b U Q δ ε R)
    (k : z ∈ forwardReach p l h b U Q δ ε) : |z-terminal δ| ≤ R := by
  obtain ⟨w,hw,hg,rfl⟩ := k
  have a := hr w hw hg
  have c := (hw.smooth.continuous.sub (Trigger.path_c1 b U Q δ).continuous).abs
  have m := (Trigger.tube_ae b U Q c R).mp a _ (Trigger.terminal_mem b U Q)
  rwa [centre_path] at m

theorem raw_upper (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (hc : Active δ ε)
    (hu : max (1/64 + ε) (rise δ ε 1) ≤ R) :
    Control p l h b U Q δ ε R := by
  refine controls d hp hz hd ?_
  intro _ _ _ _ _ m _ t ht
  exact abs_sub_le_iff.mpr ⟨((line_high m hc ht).trans
    (rise_mono hd m.error_nonneg hc ht end_time ht.2)).trans (le_max_right _ _ |>.trans hu),
    (line_deficit m ht).trans (le_max_left _ _ |>.trans hu)⟩

theorem forward_upper (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (hc : Active δ ε)
    (hr : max (terminal δ) (rise δ ε 1) ≤ R) :
    Constrained p l h b U Q δ ε R := by
  intro w hw h
  have k := (tube_rows d hp hw.smooth _ (input_cont _ _ _ _ hw.smooth.continuous) hz).mp h
  filter_upwards [ae_restrict_mem (Trigger.tube_closed b U Q).measurableSet] with x hx
  have m := line_path b U Q hd hw.smooth (hw.zero _ (arc_time _ _ x 0))
    (fun _ hs => k _ (TransportLimit.inside hx hs))
  have g := (line_high m hc hx.1).trans (rise_mono hd m.error_nonneg hc hx.1 end_time hx.1.2)
  simp only [Function.comp_apply,arc_here,lift_amp] at g
  exact abs_sub_le_iff.mpr ⟨g.trans ((le_max_right _ _).trans hr),
    (sub_le_self _ (hw.range _ hx).1).trans ((Trigger.path_tube b U Q hd.1.le hx).trans
      ((le_max_left _ _).trans hr))⟩

/-- On the stated branch, the optimal radius for the full tube is
realised at the central terminal point by one of two lifted fields. -/
theorem raw_iff (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : δ/4 ≤ ε) (hc : Active δ ε) :
    Control p l h b U Q δ ε R ↔ max (1/64+ε) (rise δ ε 1) ≤ R := by
  refine ⟨fun hr => ?_,raw_upper d hp hz hd hc⟩
  have a := (div_nonneg hd.1.le (by norm_num)).trans he
  have g := raw_member hr ((signed_floor_iff d hp hz hd a).mpr he)
  have k := raw_member hr (fixed_subset (shoot_wall d hp hz hd
    (show ε ∈ Icc (-ε) ε from right_mem_Icc.mpr (neg_le_self a))))
  rw [rise_one]
  refine max_le ?_ ((le_abs_self _).trans k)
  rw [abs_sub_le_iff,terminal] at g
  linarith only [g.2]

theorem forward_iff (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 3*Real.sqrt 3/16*δ ≤ ε) (hc : Active δ ε) :
    Constrained p l h b U Q δ ε R ↔ max (terminal δ) (rise δ ε 1) ≤ R := by
  refine ⟨fun hr => ?_,forward_upper d hp hz hd hc⟩
  have a : 0 ≤ ε := le_trans (mul_nonneg (by positivity) hd.1.le) he
  have g := terminal_forward hd a
  have k : endValue δ ε ∈ forwardReach p l h b U Q δ ε := by
    rw [forward_interval d hp hz hd a,min_eq_right hc]
    exact right_mem_Icc.mpr (g.1.trans (terminal_raw hd a).2)
  rw [rise_one]
  exact max_le (saturation_floor d hp hz hd.1 he hr)
    ((le_abs_self _).trans (forward_member hr k))

theorem raw_price (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : δ/4 ≤ ε) (hc : Active δ ε) :
    price p l h b U Q δ ε = max (1/64+ε) (rise δ ε 1) :=
  IsLeast.csInf_eq (show IsLeast {R | Control p l h b U Q δ ε R}
      (max (1/64+ε) (rise δ ε 1)) from
    ⟨(raw_iff d hp hz hd he hc).mpr le_rfl,fun _ => (raw_iff d hp hz hd he hc).mp⟩)

theorem forward_price (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 3*Real.sqrt 3/16*δ ≤ ε) (hc : Active δ ε) :
    forwardPrice p l h b U Q δ ε = max (terminal δ) (rise δ ε 1) :=
  IsLeast.csInf_eq (show IsLeast {R | Constrained p l h b U Q δ ε R}
      (max (terminal δ) (rise δ ε 1)) from
    ⟨(forward_iff d hp hz hd he hc).mpr le_rfl,fun _ => (forward_iff d hp hz hd he hc).mp⟩)

end Radii

section Threshold

open TransportBound TransportScale TransportTransition

variable {δ t ε σ r : ℝ}

variable {y f : ℝ → ℝ}

variable {b U Q α z : ℝ} {x : X}

open MeasureTheory

variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I] [DecidableEq I]
  {p : Flow C E I} {l h : I} {w : Scalar} {R : ℝ}

theorem end_lower (hd : δ ∈ Ioc (0:ℝ) (1/4)) (σ : ℝ) : σ ≤ endValue δ σ := by
  have g : 0 ≤ center δ σ 1-σ*1 := by
    refine barrier (f:=fun t => center δ σ t - σ*t) zero_le_one
      (fun t ht => ((central hd σ).rate t ht).sub ((hasDerivAt_id' t).const_mul σ))
      (by simp [(central hd σ).zero]) ?_
    intro t ht _
    rw [flow]
    linarith only [mul_nonneg (speed_range ht).1 (shape_range hd (center δ σ t)).1]
  rw [mul_one] at g
  exact sub_nonneg.mp g

theorem end_strict (hd : δ ∈ Ioc (0:ℝ) (1/4)) : StrictMono (endValue δ) := by
  intro σ r h
  let c := (r-σ)/(1+Trigger.gain δ)
  have m := Trigger.gain_nonneg δ
  have e : 0 < c := div_pos (sub_pos.mpr h) (by positivity)
  have k : c*(1+Trigger.gain δ) = r-σ := div_mul_cancel₀ _ (by positivity)
  have a : 0 ≤ center δ r 1 - center δ σ 1 - c*1 := by
    refine barrier (f:=fun t => center δ r t - center δ σ t - c*t) zero_le_one
      (fun t ht => (((central hd r).rate t ht).sub ((central hd σ).rate t ht)).sub
        ((hasDerivAt_id' t).const_mul c))
      (by simp [(central hd r).zero,(central hd σ).zero]) ?_
    intro t ht g
    dsimp only at g
    have u := law_order hd.1 (central hd σ) (central hd r) h.le ht
    have q : center δ r t-center δ σ t ≤ c :=
      (sub_neg.mp g).le.trans (mul_le_of_le_one_right e.le ht.2)
    have z := (le_abs_self _).trans (flow_lip hd.1 σ ht (center δ σ t) (center δ r t))
    rw [abs_of_nonpos (sub_nonpos.mpr u)] at z
    unfold flow at z ⊢
    linarith only [k,z,mul_le_mul_of_nonneg_left q m]
  unfold endValue
  linarith only [e,a]

/-- The active branch has a unique tolerance threshold, defined by a
single scalar shooting equation. -/
theorem threshold_unique (hd : δ ∈ Ioc (0:ℝ) (1/4)) :
    ∃! s : ℝ, s ∈ Icc (7/64:ℝ) (1/4) ∧ endValue δ s = 1/4 ∧
      ∀ ε, Active δ ε ↔ ε ≤ s := by
  have h : (1/4:ℝ) ∈ Icc (endValue δ (7/64)) (endValue δ (1/4)) :=
    ⟨active_seven hd le_rfl,end_lower hd _⟩
  obtain ⟨s,hs,e⟩ := intermediate_value_Icc (by norm_num : (7/64:ℝ) ≤ 1/4)
    (end_cont hd).continuousOn h
  exact ⟨s,⟨hs,e,fun t => by rw [Active,← e,(end_strict hd).le_iff_le]⟩,
    fun _ k => (end_strict hd).injective (k.2.1.trans e.symm)⟩

theorem phase_test (hd : 0 < δ) (hz : 0 ≤ z) :
    phase δ ε ≤ z ↔ ε ≤ 2*δ*z+z^2 := by
  rw [← (lift_strict hd).le_iff_le,lift_phase hd,lift_nonneg _ hz]

/-- An explicit range on which the signed optimal radius is affine
in the row tolerance, including both endpoints. -/
theorem raw_plateau (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : ε ∈ Icc (δ/4) (δ/8+1/256)) :
    price p l h b U Q δ ε = 1/64+ε := by
  have a : 0 ≤ ε := le_trans (div_nonneg hd.1.le (by norm_num)) he.1
  have k := (phase_test hd.1 (ε:=ε) (show (0:ℝ) ≤ 1/16 by norm_num)).mpr
    (by linarith only [he.2])
  rw [raw_price d hp hz hd he.1 (active_seven hd (by linarith only [hd.2,he.2]))]
  exact max_eq_left (by linarith only [k,rise_bound hd a])

/-- An explicit range on which the stopped field sets the price even
for the original full rows and forward transfer constraints. -/
theorem forward_plateau (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : ε ∈ Icc (3*Real.sqrt 3/16*δ) (δ/10+1/400)) :
    forwardPrice p l h b U Q δ ε = terminal δ := by
  have a : 0 ≤ ε := le_trans (mul_nonneg (by positivity) hd.1.le) he.1
  have k := (phase_test hd.1 (ε:=ε) (show (0:ℝ) ≤ 1/20 by norm_num)).mpr
    (by linarith only [he.2])
  rw [forward_price d hp hz hd he.1 (active_seven hd (by linarith only [hd.2,he.2]))]
  exact max_eq_left (by unfold terminal; linarith only [k,rise_bound hd a,he.2,hd.1])

theorem both_nonempty (hd : δ ∈ Ioc (0:ℝ) (1/100)) :
    Icc (3*Real.sqrt 3/16*δ) (δ/10+1/400) ⊆ Icc (δ/4) (δ/8+1/256) ∧
    3*Real.sqrt 3/16*δ < δ/10+1/400 := by
  have m : (4/3:ℝ) ≤ Real.sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have k : Real.sqrt 3 ≤ 7/4 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  exact ⟨Icc_subset_Icc (by linarith only [mul_le_mul_of_nonneg_right m hd.1.le])
    (by linarith only [hd.1]),
    by linarith only [hd.2,mul_le_mul_of_nonneg_right k hd.1.le]⟩

end Threshold

end Kasumi.TransportPlateau

end

#print axioms Kasumi.TransportPlateau.speed_level
#print axioms Kasumi.TransportPlateau.speed_cont
#print axioms Kasumi.TransportPlateau.speed_range
#print axioms Kasumi.TransportPlateau.amplitude_rate
#print axioms Kasumi.TransportPlateau.amplitude_zero
#print axioms Kasumi.TransportPlateau.amplitude_one
#print axioms Kasumi.TransportPlateau.exact_zero
#print axioms Kasumi.TransportPlateau.exact_one
#print axioms Kasumi.TransportPlateau.exact_rate
#print axioms Kasumi.TransportPlateau.center_clock
#print axioms Kasumi.TransportPlateau.flow_lip
#print axioms Kasumi.TransportPlateau.flow_lipschitz
#print axioms Kasumi.TransportPlateau.flow_bound
#print axioms Kasumi.TransportPlateau.flow_cont
#print axioms Kasumi.TransportPlateau.picard
#print axioms Kasumi.TransportPlateau.exists_ode
#print axioms Kasumi.TransportPlateau.exists_law
#print axioms Kasumi.TransportPlateau.central
#print axioms Kasumi.TransportPlateau.compare
#print axioms Kasumi.TransportPlateau.no_cross
#print axioms Kasumi.TransportPlateau.flow_order
#print axioms Kasumi.TransportPlateau.order
#print axioms Kasumi.TransportPlateau.law_order
#print axioms Kasumi.TransportPlateau.law_unique
#print axioms Kasumi.TransportPlateau.sensitivity
#print axioms Kasumi.TransportPlateau.end_cont
#print axioms Kasumi.TransportPlateau.end_time
#print axioms Kasumi.TransportPlateau.exact_small
#print axioms Kasumi.TransportPlateau.exact_law
#print axioms Kasumi.TransportPlateau.center_zero
#print axioms Kasumi.TransportPlateau.end_zero
#print axioms Kasumi.TransportPlateau.center_mono
#print axioms Kasumi.TransportPlateau.center_le
#print axioms Kasumi.TransportPlateau.rise_nonneg
#print axioms Kasumi.TransportPlateau.rise_zero
#print axioms Kasumi.TransportPlateau.rise_one
#print axioms Kasumi.TransportPlateau.rise_bound
#print axioms Kasumi.TransportPlateau.active_of_bound
#print axioms Kasumi.TransportPlateau.shape_sq
#print axioms Kasumi.TransportPlateau.shape_gap
#print axioms Kasumi.TransportPlateau.weighted_gap
#print axioms Kasumi.TransportPlateau.shape_transfer
#print axioms Kasumi.TransportPlateau.rise_rate
#print axioms Kasumi.TransportPlateau.rise_mono
#print axioms Kasumi.TransportPlateau.line_speed
#print axioms Kasumi.TransportPlateau.line_rate
#print axioms Kasumi.TransportPlateau.line_amp
#print axioms Kasumi.TransportPlateau.line_cap
#print axioms Kasumi.TransportPlateau.line_high
#print axioms Kasumi.TransportPlateau.line_low
#print axioms Kasumi.TransportPlateau.line_deficit
#print axioms Kasumi.TransportPlateau.floor_rate
#print axioms Kasumi.TransportPlateau.floor_zero
#print axioms Kasumi.TransportPlateau.floor_one
#print axioms Kasumi.TransportPlateau.floor_law
#print axioms Kasumi.TransportPlateau.floor_exact
#print axioms Kasumi.TransportPlateau.floor_mono
#print axioms Kasumi.TransportPlateau.floor_iff
#print axioms Kasumi.TransportPlateau.directed_cont
#print axioms Kasumi.TransportPlateau.directed_picard
#print axioms Kasumi.TransportPlateau.pos_law
#print axioms Kasumi.TransportPlateau.pos_flow_order
#print axioms Kasumi.TransportPlateau.pos_order
#print axioms Kasumi.TransportPlateau.pos_sensitivity
#print axioms Kasumi.TransportPlateau.pos_cont
#print axioms Kasumi.TransportPlateau.pos_mono
#print axioms Kasumi.TransportPlateau.pos_nonneg
#print axioms Kasumi.TransportPlateau.pos_upper
#print axioms Kasumi.TransportPlateau.centre_level
#print axioms Kasumi.TransportPlateau.centre_path
#print axioms Kasumi.TransportPlateau.centre_speed
#print axioms Kasumi.TransportPlateau.peak_level
#print axioms Kasumi.TransportPlateau.maximum_speed
#print axioms Kasumi.TransportPlateau.directed_zero
#print axioms Kasumi.TransportPlateau.pos_stopped
#print axioms Kasumi.TransportPlateau.shoot
#print axioms Kasumi.TransportPlateau.shoot_pos
#print axioms Kasumi.TransportPlateau.Trial.tol
#print axioms Kasumi.TransportPlateau.Trial.range
#print axioms Kasumi.TransportPlateau.Trial.cap
#print axioms Kasumi.TransportPlateau.DirectedTrial.range
#print axioms Kasumi.TransportPlateau.phase_c1
#print axioms Kasumi.TransportPlateau.weight_range
#print axioms Kasumi.TransportPlateau.lift_scale
#print axioms Kasumi.TransportPlateau.embed_value
#print axioms Kasumi.TransportPlateau.embed_cont
#print axioms Kasumi.TransportPlateau.embed_end
#print axioms Kasumi.TransportPlateau.embed_zero
#print axioms Kasumi.TransportPlateau.embed_wall
#print axioms Kasumi.TransportPlateau.embed_rate
#print axioms Kasumi.TransportPlateau.embed_input
#print axioms Kasumi.TransportPlateau.shape_bound
#print axioms Kasumi.TransportPlateau.center_bound
#print axioms Kasumi.TransportPlateau.active_seven
#print axioms Kasumi.TransportPlateau.high_forcing
#print axioms Kasumi.TransportPlateau.weight_lower
#print axioms Kasumi.TransportPlateau.input_scaled
#print axioms Kasumi.TransportPlateau.embed_input_le
#print axioms Kasumi.TransportPlateau.embed_residual
#print axioms Kasumi.TransportPlateau.shoot_residual
#print axioms Kasumi.TransportPlateau.read_trial
#print axioms Kasumi.TransportPlateau.read_directed
#print axioms Kasumi.TransportPlateau.shoot_wall
#print axioms Kasumi.TransportPlateau.shoot_forward
#print axioms Kasumi.TransportPlateau.arc_end
#print axioms Kasumi.TransportPlateau.terminal_raw
#print axioms Kasumi.TransportPlateau.terminal_forward
#print axioms Kasumi.TransportPlateau.fixed_subset
#print axioms Kasumi.TransportPlateau.raw_interval
#print axioms Kasumi.TransportPlateau.forward_interval
#print axioms Kasumi.TransportPlateau.stopped_iff
#print axioms Kasumi.TransportPlateau.signed_floor_iff
#print axioms Kasumi.TransportPlateau.raw_member
#print axioms Kasumi.TransportPlateau.forward_member
#print axioms Kasumi.TransportPlateau.raw_upper
#print axioms Kasumi.TransportPlateau.forward_upper
#print axioms Kasumi.TransportPlateau.raw_iff
#print axioms Kasumi.TransportPlateau.forward_iff
#print axioms Kasumi.TransportPlateau.raw_price
#print axioms Kasumi.TransportPlateau.forward_price
#print axioms Kasumi.TransportPlateau.end_lower
#print axioms Kasumi.TransportPlateau.end_strict
#print axioms Kasumi.TransportPlateau.threshold_unique
#print axioms Kasumi.TransportPlateau.phase_test
#print axioms Kasumi.TransportPlateau.raw_plateau
#print axioms Kasumi.TransportPlateau.forward_plateau
#print axioms Kasumi.TransportPlateau.both_nonempty
