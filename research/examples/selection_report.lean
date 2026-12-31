import selection_mixed
import transport_crease

/-! WP 51. A continuous corner is an exact weak solution. The two
closures agree even though this corner cannot be attained, even almost
everywhere on one side of the front, by a two-cell classical extension.
The fixed-law approximation keeps the original constitutive response. -/
noncomputable section

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

open General.Axial Onset

variable {q : Shock.Strength} {M Y Z a : ℝ} {J φ : Scalar} {F : Response}
  {d e : Delays} {z : Active.Mixed}


open Ignition.Piecewise ThermalCrease

theorem clamped (h : Continuous θ) (hh : ∀ y, 0 ≤ θ y) :
    Canonical (fun y => min (θ y) (capacity y)) :=
  ⟨h.min capacity_c1.continuous,fun y =>
    ⟨le_min (hh y) (capacity_range y).1,min_le_right _ _⟩⟩

theorem clamp_preserves (b U Q : ℝ) (θ : Vec → ℝ) :
    Ignition.wait b U Q θ = Ignition.wait b U Q (fun y => min (θ y) (capacity y)) := by
  funext x
  have h := capacity_upper b U Q x
  dsimp only [Ignition.wait,Evolve.start]
  rcases le_total (θ (Trigger.label b U Q x)) (capacity (Trigger.label b U Q x)) with hu|hu
  · rw [min_eq_left hu]
  rw [min_eq_right hu,max_eq_right (sub_nonpos.mpr (h.trans hu)),max_eq_right (sub_nonpos.mpr h)]

theorem crease_weak (b U Q : ℝ) : WeakIVP b U (Trigger.law b U Q 0) (crease b U Q) := by
  unfold crease
  rw [clamp_preserves]
  exact singular_exists b U Q (clamped
    (((continuous_const.add (continuous_apply (2 : Axis)).abs).pow 2).div_const 16)
    (fun y => by positivity))

theorem corner_system (q : Shock.Strength) (M Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) :
    let w := crease b M q.Q
    let F := Trigger.law b M q.Q 0
    let v := fun x => 1-w x
    Distributional q M Y Z b a F w v ∧ StrongRecovery q M Y Z b a w v ∧
      ¬ Solution (mixture q M Y Z b a F w v) := by
  have s := induced_system Y Z (q := q) hb ha (profile_limit (crease_weak b M q.Q))
  refine ⟨s,recover_all hb ha s,?_⟩
  intro p
  have d := Carrier.recover_c1 (w := crease b M q.Q)
    (r := Ignition.source b M q.Q 0 (crease b M q.Q)) (pair q M Y Z b a) p
  exact ThermalCrease.singular (b := b) (U := M) (Q := q.Q) (w := crease b M q.Q)
    (fun _ _ => rfl) (d.differentiable le_rfl _)

theorem strict_gap (q : Shock.Strength) (M Y Z : ℝ)
    (hz : Closed q M Y Z b a 0 z) (c : Bool) :
    let u := flow q M Y Z b a 0 (crease b M q.Q)
    let g := ComponentControl.cut (background q M Y Z b a).geo (Trigger.tube b M q.Q)
    ¬ ∀ᵐ x ∂volume.restrict (g.cell c), (z.field c liquid).e x = (u.field c liquid).e x := by
  dsimp only
  intro he
  have d := pair q M Y Z b a
  have hs := offset_smooth d hz.rows (.inl rfl) c
  have u : EqOn (offset b z liquid c) (crease b M q.Q)
      (region (ComponentControl.cut (background q M Y Z b a).geo (Trigger.tube b M q.Q)) c) := by
    refine upgrade hs.continuous (crease_cont _ _ _) ?_
    filter_upwards [he] with x hx
    unfold offset
    rw [hx,flow,Ignition.trial,(Carrier.cold d _ _ _ _).1,Ignition.base,add_sub_cancel_left]
  exact ThermalCrease.singular (b := b) (fun s ht => u (cross_live q M Y Z b a c s ht))
    (hs.differentiable le_rfl _)

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

open General.Axial Onset

variable {q : Shock.Strength} {M Y Z a : ℝ} {J φ : Scalar} {F : Response}
  {d e : Delays} {z : Active.Mixed}


theorem arbitrary_delay (b U Q : ℝ) (h : Continuous θ) (hj : ∀ y, 0 ≤ θ y) :
    WeakIVP b U (Trigger.law b U Q 0) (Ignition.wait b U Q θ) := by
  rw [clamp_preserves]
  exact singular_exists b U Q (clamped h hj)

theorem splice_zero (b U Q : ℝ) (h : Range θ) (k : Range η)
    (hx : x 0 = 0 ∨ Trigger.wall b U Q x) :
    splice (Ignition.wait b U Q θ) (Ignition.wait b U Q η) x = 0 := by
  unfold splice
  split
  · exact Ignition.wait_zero (fun y => (h y).1) hx
  · exact Ignition.wait_zero (fun y => (k y).1) hx

theorem smooth_both (b U Q : ℝ) (hr : bracketing δ d e) :
    ContDiff ℝ 1 (both b U Q e) := by
  let f := Ignition.wait b U Q e.1
  let g := Ignition.wait b U Q e.2
  have hf : Init f := fun _ hx => Ignition.wait_zero (fun y => (hr.1.1 y).1) (.inl hx)
  have hg : Init g := fun _ hx => Ignition.wait_zero (fun y => (hr.2.1 y).1) (.inl hx)
  have hp : ∀ y, 0 ≤ f y := fun y => sq_nonneg _
  have hq : ∀ y, 0 ≤ g y := fun y => sq_nonneg _
  exact splice_c1 (Ignition.wait_c1 _ _ _ hr.1.2.1) (Ignition.wait_c1 _ _ _ hr.2.2.1)
    (fun z h => (hf _ h).trans (hg _ h).symm) (fun _ h =>
      (initial_grad hf hp h).trans (initial_grad hg hq h).symm)

theorem smooth_history (b U Q : ℝ) (hr : bracketing δ d e) :
    Ignition.History b U Q 0 (both b U Q e) := by
  have hf := Trigger.law_continuous b U Q 0
  have h := splice_solution hf hf (fun _ _ => rfl)
    (arbitrary_delay b U Q hr.1.2.1.continuous fun y => (hr.1.1 y).1)
    (arbitrary_delay b U Q hr.2.2.1.continuous fun y => (hr.2.1 y).1)
  have k : WeakIVP b U (Trigger.law b U Q 0) (both b U Q e) := by
    rwa [show splice (Trigger.law b U Q 0) (Trigger.law b U Q 0) = Trigger.law b U Q 0 by
      funext x; simp only [splice,ite_self]] at h
  have hw := smooth_both b U Q hr
  refine ⟨hw,k.2.1,fun _ hx => splice_zero _ _ _ hr.1.1 hr.2.1 (.inr hx),fun x => ?_⟩
  have eq := (Ignition.along_line b U hw x (x 0)).unique (((weak_iff hf).mp k).2.2 x (x 0))
  rw [Ignition.here] at eq
  exact eq

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

open General.Axial Onset

variable {q : Shock.Strength} {M Y Z a : ℝ} {J φ : Scalar} {F : Response}
  {d e : Delays} {z : Active.Mixed}


theorem rounded_root (b U Q : ℝ) (h : Rounded δ θ η) (x : X) :
    |Real.sqrt (Ignition.wait b U Q θ x)-Real.sqrt (Ignition.wait b U Q η x)| ≤ δ := by
  rw [wait_root,wait_root]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  obtain ⟨a,r⟩ := h.2.2 (Trigger.label b U Q x)
  rwa [sub_sub_sub_cancel_left,abs_of_nonneg (sub_nonneg.mpr a)]

theorem both_range (b U Q : ℝ) (x : X) (h : Range e.1) (k : Range e.2) :
    both b U Q e x ∈ Icc (0:ℝ) (1/16) := by
  have p {θ : Vec → ℝ} (hr : Range θ) :
      Ignition.wait b U Q θ x ∈ Icc (0:ℝ) (1/16) := by
    have hp := (hr (Trigger.label b U Q x)).1
    have hh : max (Trigger.amp b U Q x - θ (Trigger.label b U Q x)) 0 ≤ 1/4 :=
      max_le ((sub_le_self _ hp).trans (Trigger.amp_bounds _ _ _ _).2) (by norm_num)
    exact ⟨sq_nonneg _,(pow_le_pow_left₀ (le_max_right _ _) hh 2).trans (by norm_num)⟩
  unfold both splice
  split
  · exact p h
  · exact p k

theorem rounded_both (b U Q : ℝ) (h : bracketing δ d e) (x : X) :
    |Real.sqrt (both b U Q d x)-Real.sqrt (both b U Q e x)| ≤ δ := by
  unfold both splice
  split
  · exact rounded_root b U Q h.1 x
  · exact rounded_root b U Q h.2 x

theorem forward_factor (b U Q : ℝ) (h : w x ∈ Icc (0:ℝ) (1/16)) :
    Ignition.source b U Q 0 w x = 2*Trigger.speed b U Q x*Real.sqrt (w x) := by
  rw [Ignition.scalar,Ignition.current_eq _ _ h.1 (h.2.trans (by norm_num)),
    zero_pow (by decide : 2 ≠ 0),zero_add]

theorem compare_roots (b U Q : ℝ) (hw : w x ∈ Icc (0:ℝ) (1/16))
    (hv : v x ∈ Icc (0:ℝ) (1/16)) (h : |Real.sqrt (w x)-Real.sqrt (v x)| ≤ δ) :
    |w x-v x| ≤ δ/2 ∧
    |Ignition.source b U Q 0 w x-Ignition.source b U Q 0 v x| ≤ 3*Real.sqrt 3/16*δ := by
  have p (u : ℝ) (hu : u ≤ 1/16) : Real.sqrt u ≤ 1/4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,hu.trans (by norm_num)⟩
  constructor
  · have e := mul_le_mul (add_le_add (p _ hw.2) (p _ hv.2)) h
      (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/4+1/4)
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg (w x)) (Real.sqrt_nonneg (v x))),
      ← abs_mul,← sq_sub_sq,Real.sq_sqrt hw.1,Real.sq_sqrt hv.1] at e
    linarith only [e]
  rw [forward_factor _ _ _ hw,forward_factor _ _ _ hv,← mul_sub,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul (by linarith only [Trigger.speed_sharp b U Q x]) h (abs_nonneg _) (by positivity)

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

open General.Axial Onset

variable {q : Shock.Strength} {M Y Z a : ℝ} {J φ : Scalar} {F : Response}
  {d e : Delays} {z : Active.Mixed}


theorem fixed_bounds (q : Shock.Strength) (M Y Z b a : ℝ) (hc : Valid d) (h : bracketing δ d e)
    (x : X) :
    |both b M q.Q d x - both b M q.Q e x| ≤ δ/2 ∧
    |Ignition.source b M q.Q 0 (both b M q.Q d) x -
      Ignition.source b M q.Q 0 (both b M q.Q e) x| ≤ 3*Real.sqrt 3/16*δ ∧
    (0 ≤ x 0 → ∀ c, SiteBound (flow q M Y Z b a 0 (both b M q.Q d))
      (flow q M Y Z b a 0 (both b M q.Q e)) c x (δ/2) (3*Real.sqrt 3/16*δ)) := by
  have hd := both_range b M q.Q x (e := d) (cap_delay hc.1) (cap_delay hc.2)
  have he := both_range b M q.Q x (e := e) h.1.1 h.2.1
  obtain ⟨u,j⟩ := compare_roots b M q.Q hd he (rounded_both b M q.Q h x)
  exact ⟨u,j,fun ht c => site_estimate q M Y Z a c ht ⟨hd.1,hd.2.trans (by norm_num)⟩
    ⟨he.1,he.2.trans (by norm_num)⟩ u j⟩

theorem unchanged_law (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hz : Distributional q M Y Z b a (Trigger.law b M q.Q 0) w v) :
    ∃ W : ℝ → Scalar,
      (∀ ε > 0, Closed q M Y Z b a 0 (flow q M Y Z b a 0 (W ε)) ∧
        ∀ x : X, |w x-W ε x| ≤ ε/2 ∧
          |Ignition.source b M q.Q 0 w x-Ignition.source b M q.Q 0 (W ε) x| ≤
            3*Real.sqrt 3/16*ε ∧
          (0 ≤ x 0 → ∀ c, SiteBound (mixture q M Y Z b a (Trigger.law b M q.Q 0) w v)
            (flow q M Y Z b a 0 (W ε)) c x (ε/2) (3*Real.sqrt 3/16*ε))) ∧
      TendstoUniformly W w (𝓝[>] 0) ∧
      TendstoUniformly (fun ε => Ignition.source b M q.Q 0 (W ε))
        (Ignition.source b M q.Q 0 w) (𝓝[>] 0) := by
  obtain ⟨d,⟨hc,rfl,rfl⟩,_⟩ := (distributional_classification q M Y Z hb ha).mp hz
  obtain ⟨H,h⟩ := choose_delays hc
  have f := fun ε hε => fixed_bounds q M Y Z b a hc (h ε hε)
  refine ⟨fun ε => both b M q.Q (H ε),fun ε hε => ⟨Onset.closed q M Y Z hb ha le_rfl
    (by norm_num) (smooth_history _ _ _ (h ε hε)),f ε hε⟩,?_,?_⟩
  · exact vanishing half_limit fun ε hε _ x => by
      rw [abs_sub_comm]
      exact (f ε hε x).1
  have hl : Tendsto (fun ε : ℝ => 3*Real.sqrt 3/16*ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).const_mul
      (3*Real.sqrt 3/16)
  exact vanishing hl fun ε hε _ x => by
    rw [abs_sub_comm]
    exact (f ε hε x).2.1

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

open General.Axial Onset

variable {q : Shock.Strength} {M Y Z a : ℝ} {J φ : Scalar} {F : Response}
  {d e : Delays} {z : Active.Mixed}


open Ignition.Piecewise

def FixedLimit (q : Shock.Strength) (M Y Z b a : ℝ)
    (f : Full (background q M Y Z b a).geo) (w v : Scalar) :=
  ∃ Zs : ℝ → Active.Mixed,
    (∀ᶠ ε in 𝓝[>] (0:ℝ), Closed q M Y Z b a 0 (Zs ε)) ∧
    TendstoLocallyUniformly (fun ε => part f b (Zs ε) liquid) w (𝓝[>] 0) ∧
    TendstoLocallyUniformly (fun ε => part f b (Zs ε) solid) v (𝓝[>] 0)

theorem exact_parts (f : Full (background q M Y Z b a).geo) (w : Scalar) :
    part f b (flow q M Y Z b a 0 w) liquid = w ∧
    part f b (flow q M Y Z b a 0 w) solid = fun x => 1-w x := by
  have d := pair q M Y Z b a
  constructor <;> funext x <;> unfold part joined offset flow Ignition.trial Ignition.base
  · rw [(Carrier.cold d _ _ _ _).1,add_sub_cancel_left]
  · rw [(Carrier.hot d _ _ _ _).1,add_sub_cancel_left]

theorem fixed_is_dense (hb : 0 ≤ b) (ha : 0 ≤ a)
    (f : Full (background q M Y Z b a).geo)
    (hz : Distributional q M Y Z b a (Trigger.law b M q.Q 0) w v) :
    FixedLimit q M Y Z b a f w v := by
  have e := (full_reduction hb ha (Trigger.law_continuous _ _ _ _) hz).2
  subst v
  obtain ⟨W,h,k,_⟩ := unchanged_law hb ha hz
  refine ⟨fun ε => flow q M Y Z b a 0 (W ε),?_,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε he using (h ε he).1
  · simp_rw [(exact_parts f _).1]
    exact k.tendstoLocallyUniformly
  simp_rw [(exact_parts f _).2]
  apply TendstoUniformly.tendstoLocallyUniformly
  rw [Metric.tendstoUniformly_iff] at k ⊢
  intro ε he
  filter_upwards [k ε he] with i h
  intro x
  simpa only [Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm] using h x

theorem fixed_closure (q : Shock.Strength) (M Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (f : Full (background q M Y Z b a).geo) :
    Distributional q M Y Z b a (Trigger.law b M q.Q 0) w v ↔ FixedLimit q M Y Z b a f w v := by
  refine ⟨fixed_is_dense hb ha f,?_⟩
  rintro ⟨Zs,h,k,j⟩
  have s := Onset.solution q M Y Z hb ha
  have d := pair q M Y Z b a
  have t := consistent (partition q M Y Z b a) s
  have lawLim : TendstoUniformly (fun _ : ℝ => Flat (Trigger.law b M q.Q 0))
      (Flat (Trigger.law b M q.Q 0)) (𝓝[>] 0) := by
    rw [Metric.tendstoUniformly_iff]
    exact fun _ he => .of_forall fun _ _ => by rwa [dist_self]
  refine (full_limit_iff q M Y Z hb ha).mpr
    ⟨closed_weak (L := fun _ => Trigger.law b M q.Q 0) (Trigger.law_continuous _ _ _ _)
      lawLim.tendstoLocallyUniformly k (h.mono fun _ hu =>
        ⟨Trigger.law_continuous _ _ _ _,piecewise_weak hb ha hu f⟩),?_⟩
  funext x
  exact tendsto_nhds_unique (point_limit j x) (((point_limit k x).const_sub 1).congr'
    (h.mono fun _ hu => (sum_law t d s hu.rows f x).symm))

end Kasumi.Selection

end

#print axioms Kasumi.Selection.clamped
#print axioms Kasumi.Selection.clamp_preserves
#print axioms Kasumi.Selection.crease_weak
#print axioms Kasumi.Selection.corner_system
#print axioms Kasumi.Selection.strict_gap
#print axioms Kasumi.Selection.arbitrary_delay
#print axioms Kasumi.Selection.splice_zero
#print axioms Kasumi.Selection.smooth_both
#print axioms Kasumi.Selection.smooth_history
#print axioms Kasumi.Selection.rounded_root
#print axioms Kasumi.Selection.both_range
#print axioms Kasumi.Selection.rounded_both
#print axioms Kasumi.Selection.forward_factor
#print axioms Kasumi.Selection.compare_roots
#print axioms Kasumi.Selection.fixed_bounds
#print axioms Kasumi.Selection.unchanged_law
#print axioms Kasumi.Selection.exact_parts
#print axioms Kasumi.Selection.fixed_is_dense
#print axioms Kasumi.Selection.fixed_closure
