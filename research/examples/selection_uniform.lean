import selection_paste

/-! Exact closure under local convergence and simultaneous uniform
recovery of the response law, the state and the realized power by problems
with a unique continuous weak solution. -/
noncomputable section

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

variable {d e : Delays}

def bracketing (δ : ℝ) (d e : Delays) := Rounded δ d.1 e.1 ∧ Rounded δ d.2 e.2

def device (b U Q δ : ℝ) (e : Delays) : Response :=
  splice (law b U Q δ e.1) (law b U Q δ e.2)

def trajectory (b U Q δ : ℝ) (e : Delays) :=
  splice (path b U Q δ e.1) (path b U Q δ e.2)

theorem choose_delays (h : Valid d) :
    ∃ H : ℝ → Delays, ∀ δ > 0, bracketing δ d (H δ) := by
  obtain ⟨f,hf⟩ := family_exists h.1
  obtain ⟨g,hg⟩ := family_exists h.2
  exact ⟨fun t => (f t,g t),fun δ hd => ⟨hf δ hd,hg δ hd⟩⟩

theorem device_equal (b U Q δ : ℝ) (e : Delays) (x : X) (hx : x 0 = 0) :
    law b U Q δ e.1 x = law b U Q δ e.2 x := by
  funext u v
  rw [law_trace b U Q _ _ (.inl hx),law_trace b U Q _ _ (.inl hx)]

theorem device_cont (b U Q : ℝ) (hd : 0 < δ) (h : bracketing δ d e) :
    ContinuousLaw (device b U Q δ e) :=
  splice_law (law_continuous _ _ _ hd (fun y => (h.1.1 y).1) h.1.2.1.continuous)
    (law_continuous _ _ _ hd (fun y => (h.2.1 y).1) h.2.2.1.continuous) (device_equal _ _ _ _ _)

theorem device_regular (b U Q : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/8) (h : bracketing δ d e) :
    Regular (device b U Q δ e) := by
  refine ⟨(lawGain δ).toNNReal,fun x => ?_⟩
  unfold device splice
  split
  · exact law_lipschitz b U Q hd hu (fun y => (h.1.1 y).1) x
  · exact law_lipschitz b U Q hd hu (fun y => (h.2.1 y).1) x

theorem device_weak (b U Q : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/8) (h : bracketing δ d e) :
    WeakIVP b U (device b U Q δ e) (trajectory b U Q δ e) :=
  splice_solution (law_continuous _ _ _ hd (fun y => (h.1.1 y).1) h.1.2.1.continuous)
    (law_continuous _ _ _ hd (fun y => (h.2.1 y).1) h.2.2.1.continuous)
    (device_equal _ _ _ _ _) (selected_path b U Q hd hu h.1.1 h.1.2.1.continuous)
    (selected_path b U Q hd hu h.2.1 h.2.2.1.continuous)

theorem trajectory_smooth (b U Q : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/8) (h : bracketing δ d e) :
    ContDiff ℝ 1 (trajectory b U Q δ e) := by
  have ha := path_init b U Q hd h.1.1
  have hb := path_init b U Q hd h.2.1
  refine splice_c1 (path_c1 b U Q hd (fun y => (h.1.1 y).1) h.1.2.1)
    (path_c1 b U Q hd (fun y => (h.2.1 y).1) h.2.2.1)
    (fun z hz => (ha z hz).trans (hb z hz).symm) (fun z hz => ?_)
  rw [initial_grad ha (fun y => (path_cap _ _ _ hd hu (fun j => (h.1.1 j).1) y).1) hz,
    initial_grad hb (fun y => (path_cap _ _ _ hd hu (fun j => (h.2.1 j).1) y).1) hz]

theorem trajectory_rate (b U Q : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/8) (h : bracketing δ d e) (x : X) :
    Carrier.rate b U (trajectory b U Q δ e) x =
      applied b (device b U Q δ e) (trajectory b U Q δ e) x := by
  have eq := (weak_iff (device_cont b U Q hd h)).mp (device_weak b U Q hd hu h)
  have he := (Ignition.along_line b U (trajectory_smooth b U Q hd hu h) x (x 0)).unique
    (eq.2.2 x (x 0))
  rwa [Ignition.here] at he

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

variable {d e : Delays} {H : ℝ → Delays}

theorem device_error (b U Q : ℝ) (hd : 0 < δ) (h : bracketing δ d e) (z : X × ℝ × ℝ) :
    |Flat (device b U Q δ e) z - Flat (Trigger.law b U Q 0) z| ≤ lawRadius δ := by
  unfold Flat device splice
  split
  · exact radius_valid b U Q hd h.1.1 _ _ _
  · exact radius_valid b U Q hd h.2.1 _ _ _

theorem history_error (b U Q : ℝ) (hd : 0 < δ) (hc : Valid d) (h : bracketing δ d e) (x : X) :
    |trajectory b U Q δ e x - both b U Q d x| ≤ δ/2 := by
  unfold trajectory both splice
  split
  · exact rounded_energy b U Q hd hc.1 h.1 x
  · exact rounded_energy b U Q hd hc.2 h.2 x

theorem transfer_error (b U Q : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/8) (hc : Valid d)
    (h : bracketing δ d e) (x : X) :
    |applied b (device b U Q δ e) (trajectory b U Q δ e) x -
      applied b (Trigger.law b U Q 0) (both b U Q d) x| ≤ supplyTolerance δ := by
  unfold applied rhs device trajectory both splice
  split
  · exact rounded_power b U Q hd hu hc.1 h.1 x
  · exact rounded_power b U Q hd hu hc.2 h.2 x

theorem supply_limit : Tendsto supplyTolerance (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous supplyTolerance :=
    continuous_const.mul (continuous_id.add (continuous_id.sqrt.div_const 4))
  simpa only [supplyTolerance,Real.sqrt_zero,zero_div,add_zero,mul_zero] using
    (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem vanishing {α : Type*} {A : ℝ → α → ℝ} {f : α → ℝ} {r : ℝ → ℝ}
    (lim : Tendsto r (𝓝[>] 0) (𝓝 0))
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1/8 → ∀ x, |A δ x - f x| ≤ r δ) :
    TendstoUniformly A f (𝓝[>] 0) := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  filter_upwards [self_mem_nhdsWithin,lim.eventually_lt_const he,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with δ hd hv hu
  intro x
  rw [Real.dist_eq,abs_sub_comm]
  exact (h δ hd (le_of_lt hu) x).trans_lt hv

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

variable {d : Delays} {H : ℝ → Delays}

theorem half_limit : Tendsto (fun δ : ℝ => δ/2) (𝓝[>] 0) (𝓝 0) := by
  simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).div_const 2

theorem converge_law (b U Q : ℝ) (h : ∀ δ > 0, bracketing δ d (H δ)) :
    TendstoUniformly (fun δ => Flat (device b U Q δ (H δ))) (Flat (Trigger.law b U Q 0))
      (𝓝[>] 0) :=
  vanishing radius_limit (fun δ hd _ => device_error b U Q hd (h δ hd))

theorem converge_state (b U Q : ℝ) (hc : Valid d) (h : ∀ δ > 0, bracketing δ d (H δ)) :
    TendstoUniformly (fun δ => trajectory b U Q δ (H δ)) (both b U Q d) (𝓝[>] 0) :=
  vanishing half_limit (fun δ hd _ => history_error b U Q hd hc (h δ hd))

theorem converge_power (b U Q : ℝ) (hc : Valid d) (h : ∀ δ > 0, bracketing δ d (H δ)) :
    TendstoUniformly (fun δ => applied b (device b U Q δ (H δ)) (trajectory b U Q δ (H δ)))
      (applied b (Trigger.law b U Q 0) (both b U Q d)) (𝓝[>] 0) :=
  vanishing supply_limit (fun δ hd hu => transfer_error b U Q hd hu hc (h δ hd))

def UniqueRegular (b U : ℝ) (F : Response) (v : Scalar) :=
  ContinuousLaw F ∧ Regular F ∧ ContDiff ℝ 1 v ∧ WeakIVP b U F v ∧
  ∀ w, WeakIVP b U F w → w = v

theorem single (b U Q : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/8) {e : Delays} (h : bracketing δ d e) :
    UniqueRegular b U (device b U Q δ e) (trajectory b U Q δ e) := by
  have c := device_cont b U Q hd h
  have r := device_regular b U Q hd hu h
  have w := device_weak b U Q hd hu h
  exact ⟨c,r,trajectory_smooth b U Q hd hu h,w,fun _ k => weak_unique c r k w⟩

def UniformLimit (b U Q : ℝ) (w : Scalar) :=
  ∃ (L : ℝ → Response) (W : ℝ → Scalar),
    (∀ᶠ δ in 𝓝[>] (0:ℝ), UniqueRegular b U (L δ) (W δ)) ∧
    TendstoUniformly (fun δ => Flat (L δ)) (Flat (Trigger.law b U Q 0)) (𝓝[>] 0) ∧
    TendstoUniformly W w (𝓝[>] 0) ∧
    TendstoUniformly (fun δ => applied b (L δ) (W δ)) (applied b (Trigger.law b U Q 0) w)
      (𝓝[>] 0)

def LocalLimit (b U Q : ℝ) (w : Scalar) :=
  ∃ (L : ℝ → Response) (W : ℝ → Scalar),
    (∀ᶠ δ in 𝓝[>] (0:ℝ), ContinuousLaw (L δ) ∧ WeakIVP b U (L δ) (W δ)) ∧
    TendstoLocallyUniformly (fun δ => Flat (L δ)) (Flat (Trigger.law b U Q 0)) (𝓝[>] 0) ∧
    TendstoLocallyUniformly W w (𝓝[>] 0)

theorem select_all (hw : WeakIVP b U (Trigger.law b U Q 0) w) : UniformLimit b U Q w := by
  obtain ⟨d,⟨hc,rfl⟩,_⟩ := both_complete hw
  obtain ⟨H,h⟩ := choose_delays hc
  refine ⟨fun δ => device b U Q δ (H δ),fun δ => trajectory b U Q δ (H δ),?_,
    converge_law b U Q h,converge_state b U Q hc h,converge_power b U Q hc h⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with δ hd hu
  exact single b U Q hd (le_of_lt hu) (h δ hd)

theorem uniform_local (h : UniformLimit b U Q w) : LocalLimit b U Q w := by
  obtain ⟨L,W,he,hf,hw,_⟩ := h
  exact ⟨L,W,he.mono fun _ hi => ⟨hi.1,hi.2.2.2.1⟩,
    hf.tendstoLocallyUniformly,hw.tendstoLocallyUniformly⟩

theorem local_solution (h : LocalLimit b U Q w) : WeakIVP b U (Trigger.law b U Q 0) w := by
  obtain ⟨_,_,he,hf,hw⟩ := h
  exact closed_weak (Trigger.law_continuous _ _ _ _) hf hw he

theorem closure_exact (b U Q : ℝ) (w : Scalar) :
    (WeakIVP b U (Trigger.law b U Q 0) w ↔ UniformLimit b U Q w) ∧
    (WeakIVP b U (Trigger.law b U Q 0) w ↔ LocalLimit b U Q w) :=
  ⟨⟨select_all,fun h => local_solution (uniform_local h)⟩,
    ⟨fun h => uniform_local (select_all h),local_solution⟩⟩

end Kasumi.Selection

end

#print axioms Kasumi.Selection.choose_delays
#print axioms Kasumi.Selection.device_equal
#print axioms Kasumi.Selection.device_cont
#print axioms Kasumi.Selection.device_regular
#print axioms Kasumi.Selection.device_weak
#print axioms Kasumi.Selection.trajectory_smooth
#print axioms Kasumi.Selection.trajectory_rate
#print axioms Kasumi.Selection.device_error
#print axioms Kasumi.Selection.history_error
#print axioms Kasumi.Selection.transfer_error
#print axioms Kasumi.Selection.supply_limit
#print axioms Kasumi.Selection.vanishing
#print axioms Kasumi.Selection.half_limit
#print axioms Kasumi.Selection.converge_law
#print axioms Kasumi.Selection.converge_state
#print axioms Kasumi.Selection.converge_power
#print axioms Kasumi.Selection.single
#print axioms Kasumi.Selection.select_all
#print axioms Kasumi.Selection.uniform_local
#print axioms Kasumi.Selection.local_solution
#print axioms Kasumi.Selection.closure_exact
