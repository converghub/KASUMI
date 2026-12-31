import onset_base

/-! Limits of recovery at both sides of a moving compressive front. -/
noncomputable section

namespace Kasumi.Onset
open General Coupled MeasureTheory Set Filter
open scoped Topology

variable (q : Shock.Strength) (M Y Z b a : ℝ)

/-- At the terminal time the last centre line is on the front. Each of
the two open sides still sees the whole peak in essential supremum. -/
def flank (c : Bool) := interior (Trigger.tube b M q.Q) ∩ (background q M Y Z b a).geo.cell c

theorem open_flank (c : Bool) : IsOpen (flank q M Y Z b a c) :=
  isOpen_interior.inter (MovingGraph.cells_open (Shock.plane (M-q.Q)) c)

theorem seen (c : Bool) : Shock.event q M 1 ∈ closure (flank q M Y Z b a c) := by
  let f := fun r : ℝ => Trigger.terminal (M+MovingGraph.sideSign c*r) q.Q
  have fc : Continuous f := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [f,Trigger.terminal] <;> fun_prop
  have hz : (0:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact left_mem_Icc.mpr zero_le_one
  have h := image_closure_subset_closure_image fc (mem_image_of_mem f hz)
  rw [center,show Trigger.terminal M q.Q = f 0 by simp [f]]
  refine closure_minimal (t := closure (flank q M Y Z b a c)) ?_ isClosed_closure h
  rintro x ⟨r,hr,rfl⟩
  have ht : f r ∈ Trigger.tube b M q.Q := by
    refine ⟨right_mem_Icc.mpr zero_le_one,fun i => ?_⟩
    have hrr : M+MovingGraph.sideSign c*r-q.Q - M+q.Q = MovingGraph.sideSign c*r := by ring
    fin_cases i <;> simp [f,Trigger.terminal,Trigger.label,hrr]
    rw [abs_mul,abs_of_pos hr.1]
    cases c <;> simp [MovingGraph.sideSign,hr.2.le]
  have hc : f r ∈ (background q M Y Z b a).geo.cell c := by
    change 0 < MovingGraph.sideSign c * (M+MovingGraph.sideSign c*r-q.Q-(M-q.Q)*1)
    cases c <;> simp [MovingGraph.sideSign] <;> linarith [hr.1]
  have o : IsOpen ((background q M Y Z b a).geo.cell c) :=
    MovingGraph.cells_open (Shock.plane (M-q.Q)) c
  apply mem_closure_iff.mpr
  intro s ho hs
  obtain ⟨x,⟨h₁,h₂⟩,h₃⟩ := mem_closure_iff.mp (Trigger.tube_dense b M q.Q ht)
    _ (ho.inter o) ⟨hs,hc⟩
  exact ⟨x,h₁,h₃,h₂⟩

theorem live (c : Bool) :
    Shock.event q M 1 ∈ Ignition.Piecewise.region (background q M Y Z b a).geo c := by
  intro r hr
  have a₁ := mem_closure_iff.mp (seen q M Y Z b a c) _ Metric.isOpen_ball (Metric.mem_ball_self hr)
  apply lt_of_lt_of_le ((Metric.isOpen_ball.inter (open_flank q M Y Z b a c)).measure_pos volume a₁)
  exact measure_mono fun _ h => ⟨h.2.2,h.1⟩

theorem detected (c : Bool) {s : Set X} (ho : IsOpen s) (hx : Shock.event q M 1 ∈ s) :
    0 < volume (s ∩ flank q M Y Z b a c) :=
  (ho.inter (open_flank q M Y Z b a c)).measure_pos volume
    (mem_closure_iff.mp (seen q M Y Z b a c) _ ho hx)

theorem crossing (c : Bool) (δ : ℝ) {e p : ℝ} (he : e < 1/64+δ/4) (hp : p < 1/32+δ/4)
    {s : Set X} (ho : IsOpen s) (hx : Shock.event q M 1 ∈ s) :
    0 < volume {x ∈ s ∩ flank q M Y Z b a c |
      e < Trigger.path b M q.Q δ x ∧ p < Trigger.power b M q.Q δ x} := by
  have j := front_values q M b δ
  have hc := (Trigger.path_c1 b M q.Q δ).continuous
  have hr := (Trigger.power_c1 b M q.Q δ).continuous
  have h := detected q M Y Z b a c
    (ho.inter ((isOpen_lt (continuous_const (y := e)) hc).inter
      (isOpen_lt (continuous_const (y := p)) hr)))
    ⟨hx,he.trans_eq j.1.symm,hp.trans_eq j.2.symm⟩
  exact h.trans_le (measure_mono fun _ z => ⟨⟨z.1.1,z.2⟩,z.1.2⟩)

end Kasumi.Onset

namespace Kasumi.Onset
open General Coupled MeasureTheory Set Ignition Ignition.Piecewise
open General.Axial

variable (q : Shock.Strength) (M Y Z : ℝ) {b a δ : ℝ} {w v : Scalar}

/-- All imposed mechanical and thermal data, including the complete
state at the initial time and on the moving lateral wall. -/
def Same (b : ℝ) (z y : Active.Mixed) :=
  z.geo = y.geo ∧ z.mode = y.mode ∧ z.phase = y.phase ∧ z.transfer = y.transfer ∧
  (∀ c i, (z.field c i).W = (y.field c i).W ∧ (z.field c i).q = (y.field c i).q ∧
    (z.field c i).τ = (y.field c i).τ) ∧
  ∀ x : X, x 0 = 0 ∨ Trigger.wall b M q.Q x → ∀ c i,
    traceAt (z.field c i) x (z.entropy c i x) = traceAt (y.field c i) x (y.entropy c i x) ∧
    (z.field c i).F x = (y.field c i).F x ∧ (z.field c i).pressure x = (y.field c i).pressure x ∧
    z.input c x = y.input c x

theorem common (hb : 0 ≤ b) (ha : 0 ≤ a) (f : History b M q.Q δ w) {ε : ℝ}
    (g : History b M q.Q ε v) :
    Same q M b (flow q M Y Z b a δ w) (flow q M Y Z b a ε v) := by
  have p := pair q M Y Z b a
  have s := solution q M Y Z hb ha
  refine ⟨rfl,rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl,rfl⟩,fun _ hx c i => ?_⟩
  obtain ⟨v₁,v₂,v₃,_,v₄,_⟩ := identical_data (fit p s f) (fit p s g) hx c i
  exact ⟨v₁,v₂,v₃,v₄⟩

theorem law (b a δ : ℝ) (w : Scalar) (c : Bool) (x : X) :
    let z := flow q M Y Z b a δ w
    let g := background q M Y Z b a
    let j := Trigger.law b M q.Q δ x ((z.field c liquid).e x) ((z.field c solid).e x)
    z.input c x liquid = g.input c x liquid + j ∧
    z.input c x solid = g.input c x solid - j ∧
    ∀ i, i ≠ liquid → i ≠ solid → z.input c x i = g.input c x i :=
  coupled (pair q M Y Z b a) q.Q δ w c x

theorem bifurcation (b a : ℝ) (c : Bool)
    {e p : ℝ} (he : e < 1/64) (hp : p < 1/32) {s : Set X} (ho : IsOpen s)
    (hx : Shock.event q M 1 ∈ s) :
    let z := flow q M Y Z b a 0 (Trigger.path b M q.Q 0)
    let y := flow q M Y Z b a 0 0
    0 < volume {x ∈ s ∩ flank q M Y Z b a c |
      e < (z.field c liquid).e x - (y.field c liquid).e x ∧
      e < (y.field c solid).e x - (z.field c solid).e x ∧
      p < z.input c x liquid - y.input c x liquid ∧
      p < y.input c x solid - z.input c x solid} := by
  have h := crossing q M Y Z b a c 0 (e := e) (p := p) (by linarith) (by linarith) ho hx
  refine h.trans_le (measure_mono fun x h => ?_)
  have d := pair q M Y Z b a
  dsimp only [flow,trial,mem_setOf_eq]
  simp only [(Carrier.cold d _ _ c x).1,(Carrier.cold d _ _ c x).2.1,
    (Carrier.hot d _ _ c x).1,(Carrier.hot d _ _ c x).2.1,Pi.zero_apply,
    active_source b M q.Q (δ := 0) le_rfl (by norm_num),at_rest b M q.Q le_rfl,mul_zero,
    add_sub_add_left_eq_sub,sub_sub_sub_cancel_left,sub_zero,sub_sub_cancel]
  exact ⟨h.1,h.2.1,h.2.1,h.2.2,h.2.2⟩

theorem not_unique (hb : 0 ≤ b) (ha : 0 ≤ a) :
    let z := flow q M Y Z b a 0 (Trigger.path b M q.Q 0)
    let y := flow q M Y Z b a 0 0
    let g := background q M Y Z b a
    Free g z liquid solid b M q.Q 0 ∧ Free g y liquid solid b M q.Q 0 ∧ Same q M b z y ∧
    z ≠ y ∧ ∀ φ, Test univ φ → z.snapshot = y.snapshot ∧ ∀ d, z.eight φ d = y.eight φ d := by
  have l := pair q M Y Z b a
  have s := solution q M Y Z hb ha
  have u := Ignition.active b M q.Q (δ := 0) le_rfl (by norm_num)
  have v := stopped b M q.Q
  refine ⟨actual l (fit l s u),actual l (fit l s v),common q M Y Z hb ha u v,?_,?_⟩
  · intro h
    have h₁ := congrArg (fun z : Active.Mixed => (z.field false liquid).e (Shock.event q M 1)) h
    dsimp only [flow,trial] at h₁
    rw [(Carrier.cold l _ _ _ _).1,(Carrier.cold l _ _ _ _).1,(front_values q M b 0).1] at h₁
    norm_num at h₁
  intro φ h
  obtain ⟨_,j,_,_,_,_,_,_,r⟩ := identical q M Y Z hb ha h 0 0 (Trigger.path b M q.Q 0) 0
  exact ⟨j,r⟩

theorem sharp_energy (hb : 0 ≤ b) (ha : 0 ≤ a) (c : Bool) (m : ℝ) :
    let g := background q M Y Z b a
    let x := Shock.event q M 1
    (∃ z, Free g z liquid solid b M q.Q 0 ∧ (z.field c liquid).e x = 1+b^2+m) ↔
      m ∈ Icc (0:ℝ) (1/64) := by
  have k := partition q M Y Z b a
  have s := solution q M Y Z hb ha
  have r := possible (consistent k s) (pair q M Y Z b a) s (fill k s.cover) q.Q
    (live q M Y Z b a c) (by rw [center];exact zero_le_one) m
  rw [center,Trigger.amp_center b M q.Q rfl rfl rfl rfl] at r
  simp only [base,show Trigger.terminal M q.Q 0 = 1 by rfl,mul_one] at r
  rw [center]
  norm_num at r
  exact r

theorem determined (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : δ ∈ Ioc (0:ℝ) (1/4)) :
    let g := background q M Y Z b a
    Free g (flow q M Y Z b a δ (Trigger.path b M q.Q δ)) liquid solid b M q.Q δ ∧
    ∀ z, Free g z liquid solid b M q.Q δ → ∀ c x, x ∈ region g.geo c → 0 ≤ x 0 →
      (z.field c liquid).e x = base b x + Trigger.path b M q.Q δ x ∧
      (z.field c solid).e x = base b x + (1-Trigger.path b M q.Q δ x) ∧
      exchange b M q.Q δ z liquid solid c x = Trigger.power b M q.Q δ x := by
  have k := partition q M Y Z b a
  have s := solution q M Y Z hb ha
  have d := pair q M Y Z b a
  exact ⟨actual d (fit d s (Ignition.active b M q.Q hd.1.le hd.2)),fun _ h _ _ hx ht =>
    determined_pair (consistent k s) d s h (fill k s.cover) hd.1 hd.2 hx ht⟩

end Kasumi.Onset

namespace Kasumi.Onset
open General Coupled MeasureTheory Set Ignition Ignition.Piecewise

variable (q : Shock.Strength) (M Y Z : ℝ) {b a : ℝ}

def Center (b a e p : ℝ) :=
  let g := background q M Y Z b a
  ∃ w, History b M q.Q 0 w ∧
    ∀ y, Free g y liquid solid b M q.Q 0 → Risk g y (flow q M Y Z b a 0 w)
      liquid solid b M q.Q e p

theorem tradeoff (hb : 0 ≤ b) (ha : 0 ≤ a) (e p : ℝ) :
    Center q M Y Z b a e p ↔ 1/2 ≤ e ∧ fastest ≤ p ∧ 1 ≤ e+p^2 := by
  have d := pair q M Y Z b a
  have s := solution q M Y Z hb ha
  have k := partition q M Y Z b a
  constructor
  · rintro ⟨w,hw,h⟩
    exact (free_region k d s q.Q e p).mp ⟨_,actual d (fit d s hw),h⟩
  intro f
  obtain ⟨w,hw,hc⟩ := (error_tradeoff b M q.Q e p).mpr f
  have a₀ := fill k s.cover
  have t := consistent k s
  refine ⟨_,hw,fun y hy => (risk_iff k d s hy (actual d (fit d s hw)) a₀ e p).mpr ?_⟩
  rw [recovers d]
  exact against_track hc (trajectory t d s hy a₀)

theorem simultaneous (hb : 0 ≤ b) (ha : 0 ≤ a) (r : ℝ) :
    Center q M Y Z b a r r ↔ (Real.sqrt 5-1)/2 ≤ r :=
  ((tradeoff q M Y Z hb ha r r).trans (error_tradeoff b M q.Q r r).symm).trans
    (joint_optimal b M q.Q r)

theorem relaxation (hb : 0 ≤ b) (ha : 0 ≤ a) (e p : ℝ) :
    FreeCenter (background q M Y Z b a) liquid solid b M q.Q e p ↔
      Center q M Y Z b a e p :=
  (free_region (partition q M Y Z b a) (pair q M Y Z b a)
    (solution q M Y Z hb ha) q.Q e p).trans (tradeoff q M Y Z hb ha e p).symm

theorem radius (hb : 0 ≤ b) (ha : 0 ≤ a) {δ : ℝ} (hd : 0 ≤ δ) (R : ℝ) :
    Carrier.Within (flow q M Y Z b a δ 0) R ↔ 3*Real.sqrt 3/16*δ ≤ R :=
  rest_error (pair q M Y Z b a) (solution q M Y Z hb ha) rfl hd q.Q R

theorem near_miss (hb : 0 ≤ b) (ha : 0 ≤ a) {ε : ℝ} (he : 0 < ε) :
    ∃ δ ∈ Ioc (0:ℝ) (1/4),
      let z := flow q M Y Z b a δ (Trigger.path b M q.Q δ)
      let y := flow q M Y Z b a δ 0
      Solution z ∧ ¬ Solution y ∧ Carrier.Within y ε ∧ Same q M b z y ∧
      (∀ φ, Test univ φ → WeakSystem y φ ∧ y.snapshot = z.snapshot ∧
        ∀ d, y.eight φ d = z.eight φ d) ∧
      ∀ c, ∀ s : Set X, IsOpen s → Shock.event q M 1 ∈ s →
        0 < volume {x ∈ s ∩ flank q M Y Z b a c |
          1/64 < (z.field c liquid).e x - (y.field c liquid).e x} := by
  let δ := min ε (1/4)
  have hd : 0 < δ := lt_min he (by norm_num)
  have hu : δ ≤ 1/4 := min_le_right _ _
  have d := pair q M Y Z b a
  have g := solution q M Y Z hb ha
  have f := fit d g (active b M q.Q hd.le hu)
  refine ⟨δ,⟨hd,hu⟩, f.solution,false_solution d g rfl hd q.Q,?_,?_,?_,?_⟩
  · apply (radius q M Y Z hb ha hd.le ε).mpr
    have sq : Real.sqrt 3 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    exact (mul_le_of_le_one_left hd.le (by linarith : 3*Real.sqrt 3/16 ≤ 1)).trans
      (min_le_left _ _)
  · have h₀ := common q M Y Z hb ha (active b M q.Q hd.le hu) (stopped b M q.Q)
    obtain ⟨j,k,l,m,n,t⟩ := h₀
    refine ⟨j,k,l,m,n,fun x hx c i => ?_⟩
    obtain ⟨v₁,v₂,v₃,v₄⟩ := t x hx c i
    refine ⟨?_,v₂,v₃,?_⟩
    · exact v₁
    have hr : source b M q.Q 0 0 x = source b M q.Q δ 0 x := by
      unfold source
      rw [Trigger.law_trace _ _ _ _ hx,Trigger.law_trace _ _ _ _ hx]
    exact v₄.trans (Carrier.coincide (background q M Y Z b a) liquid solid
      (w := 0) (v := 0) (x := x) rfl hr c i).2.2.2.2.1
  · intro φ t
    obtain ⟨h₀,h₁,_,_,_,_,_,_,h₂⟩ := identical q M Y Z hb ha t δ δ 0 (Trigger.path b M q.Q δ)
    exact ⟨h₀,h₁,h₂⟩
  intro c s ho hx
  have hl := crossing q M Y Z b a c δ (e := 1/64) (p := 0) (by linarith) (by linarith) ho hx
  refine hl.trans_le (measure_mono fun x j => ⟨j.1,?_⟩)
  unfold flow trial
  rw [(Carrier.cold d _ _ c x).1,(Carrier.cold d _ _ c x).1,add_sub_add_left_eq_sub,
    Pi.zero_apply,sub_zero]
  exact j.2.1

end Kasumi.Onset

namespace Kasumi.Onset
open General Coupled MeasureTheory Set Ignition Ignition.Piecewise

variable (q : Shock.Strength) (M Y Z b a : ℝ)

def constrained (P : Active.Mixed → Prop) (e p : ℝ) :=
  ∃ z, P z ∧ ∀ y, P y → Risk (background q M Y Z b a) y z liquid solid b M q.Q e p

/-- Successively imposing further equations preserves the optimal
region as long as the two observed components still satisfy their
rows and all the smooth waiting histories remain possible. -/
structure Included (P : Active.Mixed → Prop) : Prop where
  inside : ∀ z, P z → Free (background q M Y Z b a) z liquid solid b M q.Q 0
  rich : ∀ w, History b M q.Q 0 w → P (flow q M Y Z b a 0 w)

variable {b a}
theorem restriction (hb : 0 ≤ b) (ha : 0 ≤ a) {P : Active.Mixed → Prop}
    (m : Included q M Y Z b a P) (e p : ℝ) :
    constrained q M Y Z b a P e p ↔ 1/2 ≤ e ∧ fastest ≤ p ∧ 1 ≤ e+p^2 := by
  have d := pair q M Y Z b a
  have s := solution q M Y Z hb ha
  have k := partition q M Y Z b a
  have f := fill k s.cover
  constructor
  · rintro ⟨z,hz,h⟩
    have r := m.inside z hz
    apply (error_tradeoff b M q.Q e p).mp
    refine sufficient b M q.Q (required (trajectory (consistent k s) d s r f) ?_)
    intro w hw
    have j := (risk_iff k d s (actual d (fit d s hw)) r f e p).mp (h _ (m.rich w hw))
    rwa [recovers d] at j
  intro f
  obtain ⟨w,hw,t⟩ := (tradeoff q M Y Z hb ha e p).mpr f
  exact ⟨_,m.rich _ hw,fun z h => t _ (m.inside z h)⟩

theorem threshold (hb : 0 ≤ b) (ha : 0 ≤ a) {P : Active.Mixed → Prop}
    (m : Included q M Y Z b a P) (r : ℝ) :
    constrained q M Y Z b a P r r ↔ joint ≤ r :=
  ((restriction q M Y Z hb ha m r r).trans (error_tradeoff b M q.Q r r).symm).trans
    (joint_optimal b M q.Q r)

/-- Even independent estimates need half both widths. These estimates use
the cold energy and its input in the physical cell at each point. -/
def Separate (P : Active.Mixed → Prop) (b e p : ℝ) :=
  ∃ u v : Bool → Scalar, ∀ y, P y →
    ∀ᵐ x ∂volume.restrict (Trigger.tube b M q.Q), ∀ c, x ∈ y.geo.cell c →
      64*|(y.field c liquid).e x-u c x| ≤ e ∧ 32*|y.input c x liquid-v c x| ≤ p

theorem separate (hb : 0 ≤ b) (ha : 0 ≤ a) {P : Active.Mixed → Prop}
    (m : Included q M Y Z b a P) (e p : ℝ) :
    Separate q M P b e p ↔ 1/2 ≤ e ∧ 1/2 ≤ p := by
  have d := pair q M Y Z b a
  have s := solution q M Y Z hb ha
  have k := partition q M Y Z b a
  have t := consistent k s
  have f := fill k s.cover
  let g := background q M Y Z b a
  constructor
  · rintro ⟨u,v,h⟩
    have c := s.cover
    rw [k.global,Measure.restrict_univ] at c
    classical
    let i := fun x => if x ∈ g.geo.cell true then true else false
    have ci : ∀ᵐ x ∂volume, x ∈ g.geo.cell (i x) := by
      filter_upwards [c] with x hx
      unfold i
      split
      · assumption
      rename_i h₁
      obtain ⟨z,hh⟩ := hx.exists
      cases z
      · exact hh
      exact (h₁ hh).elim
    apply (independent b M q.Q e p).mp
    refine ⟨fun x => u (i x) x-base b x, fun x => v (i x) x-g.input (i x) x liquid,
      fun w hw => ?_⟩
    filter_upwards [h _ (m.rich _ hw),ae_restrict_of_ae (s := Trigger.tube b M q.Q) ci] with x hx hi
    have r := hx (i x) hi
    dsimp only [flow,trial] at r
    rw [(Carrier.cold d _ _ _ _).1,(Carrier.cold d _ _ _ _).2.1] at r
    rw [sub_sub_eq_add_sub,sub_sub_eq_add_sub (source b M q.Q 0 w x),
      add_comm (w x),add_comm (source b M q.Q 0 w x)]
    exact r
  intro a₁
  obtain ⟨u,v,h⟩ := (independent b M q.Q e p).mpr a₁
  refine ⟨fun _ x => base b x+u x,fun c x => g.input c x liquid+v x,fun y hy => ?_⟩
  have ry := m.inside _ hy
  have p₁ := ae_restrict_of_ae (s := Trigger.tube b M q.Q) (pair_at k t d s ry f)
  filter_upwards [against_track h (trajectory t d s ry f),p₁] with x hx h₁ c hc
  rw [ry.geometry] at hc
  rw [(h₁ c hc).1,(h₁ c hc).2.2.1,add_sub_add_left_eq_sub]
  exact ⟨hx.1,by unfold g;rw [add_sub_add_left_eq_sub];exact hx.2⟩

end Kasumi.Onset

end

#print axioms Kasumi.Onset.open_flank
#print axioms Kasumi.Onset.seen
#print axioms Kasumi.Onset.live
#print axioms Kasumi.Onset.detected
#print axioms Kasumi.Onset.crossing
#print axioms Kasumi.Onset.common
#print axioms Kasumi.Onset.law
#print axioms Kasumi.Onset.bifurcation
#print axioms Kasumi.Onset.not_unique
#print axioms Kasumi.Onset.sharp_energy
#print axioms Kasumi.Onset.determined
#print axioms Kasumi.Onset.tradeoff
#print axioms Kasumi.Onset.simultaneous
#print axioms Kasumi.Onset.relaxation
#print axioms Kasumi.Onset.radius
#print axioms Kasumi.Onset.near_miss
#print axioms Kasumi.Onset.restriction
#print axioms Kasumi.Onset.threshold
#print axioms Kasumi.Onset.separate
