import onset_readout
import onset_bounds
import onset_entropy

/-! A closed thermal problem and its reconstruction from a final spatial observation. -/
noncomputable section

namespace Kasumi.Onset
open General Coupled MeasureTheory Set Ignition Ignition.Piecewise
open General.Axial

variable (q : Shock.Strength) (M Y Z b a δ : ℝ)

/-- Only the energies of the selected liquid and solid can vary.
The supply is evaluated on their actual values, including on the
sheet. The balance equations, initial and lateral data, positivity
and an entropy test are imposed simultaneously. -/
structure Closed (z : Active.Mixed) : Prop where
  rows : Free (background q M Y Z b a) z liquid solid b M q.Q δ
  data : Same q M b z (flow q M Y Z b a 0 0)
  fixed : ∀ c i, i ≠ liquid → i ≠ solid →
    z.field c i = (background q M Y Z b a).field c i ∧
    z.entropy c i = (background q M Y Z b a).entropy c i
  caloric : ∀ c i, i = liquid ∨ i = solid → ∀ x, z.entropy c i x = Real.log ((z.field c i).e x)
  feedback : ∀ c x,
    let g := background q M Y Z b a
    let j := exchange b M q.Q δ z liquid solid c x
    z.input c x liquid = g.input c x liquid + j ∧
    z.input c x solid = g.input c x solid - j ∧
    ∀ i, i ≠ liquid → i ≠ solid → z.input c x i = g.input c x i
  warm : ∀ c i (x : X), 0 ≤ x 0 → 0 < (z.field c i).e x
  tests : ∀ φ, Test univ φ → Admissible z φ ∧ WeakSystem z φ
  entropy : ∀ φ, Test univ φ → (∀ x ∈ tsupport φ, 0 ≤ x 0) → (∀ x, 0 ≤ φ x) → φ ≠ 0 →
    0 < z.geo.action φ (Entropy.total z)

variable {b a δ} {w : Scalar}

theorem closed (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ δ) (hu : δ ≤ 1/4)
    (hw : History b M q.Q δ w) :
    Closed q M Y Z b a δ (flow q M Y Z b a δ w) where
  rows := actual (pair q M Y Z b a) (fit (pair q M Y Z b a) (solution q M Y Z hb ha) hw)
  data := common q M Y Z hb ha hw (stopped b M q.Q)
  fixed c i hl hh := by
    have h := Carrier.unchanged (background q M Y Z b a) w (source b M q.Q δ w) c hl hh
    exact ⟨h.1,h.2.1⟩
  caloric c i hi x := by
    simp only [flow,trial,Carrier.shift,Carrier.addE,if_pos hi]
  feedback := law q M Y Z b a δ w
  warm := positive q M Y Z hb ha hw hd hu
  tests φ t := ⟨(universal q M Y Z hb ha hw t).1,(universal q M Y Z hb ha hw t).2.1⟩
  entropy _ t := Entropy.weak_positive Y Z hb ha hw hd hu t

theorem included (hb : 0 ≤ b) (ha : 0 ≤ a) :
    Included q M Y Z b a (Closed q M Y Z b a 0) :=
  ⟨fun _ h => h.rows,fun _ hw => closed q M Y Z hb ha le_rfl (by norm_num) hw⟩

theorem sharp_region (hb : 0 ≤ b) (ha : 0 ≤ a) (e p : ℝ) :
    let P := Closed q M Y Z b a 0
    (constrained q M Y Z b a P e p ↔ 1/2 ≤ e ∧ fastest ≤ p ∧ 1 ≤ e+p^2) ∧
    (Separate q M P b e p ↔ 1/2 ≤ e ∧ 1/2 ≤ p) :=
  ⟨restriction q M Y Z hb ha (included q M Y Z hb ha) e p,
    separate q M Y Z hb ha (included q M Y Z hb ha) e p⟩

theorem sharp_radius (hb : 0 ≤ b) (ha : 0 ≤ a) (r : ℝ) :
    constrained q M Y Z b a (Closed q M Y Z b a 0) r r ↔ (Real.sqrt 5-1)/2 ≤ r :=
  threshold q M Y Z hb ha (included q M Y Z hb ha) r

theorem obstruction (hb : 0 < b) (ha : 0 ≤ a) :
    ∃ z y, Closed q M Y Z b a 0 z ∧ Closed q M Y Z b a 0 y ∧
    Same q M b z y ∧ z ≠ y ∧
    (∀ φ, Test univ φ → z.snapshot = y.snapshot ∧ ∀ d, z.eight φ d = y.eight φ d) ∧
    (∃ φ, Test univ φ ∧ φ (Shock.event q M 1) = 1 ∧
      ∀ d i, General.physical i → 0 < z.eight φ d i) ∧
    (∀ c, ∀ e < (1:ℝ)/64, ∀ p < (1:ℝ)/32, ∀ s : Set X, IsOpen s → Shock.event q M 1 ∈ s →
      0 < volume {x ∈ s ∩ flank q M Y Z b a c |
        e < (z.field c liquid).e x - (y.field c liquid).e x ∧
        e < (y.field c solid).e x - (z.field c solid).e x ∧
        p < z.input c x liquid - y.input c x liquid ∧
        p < y.input c x solid - z.input c x solid}) := by
  obtain ⟨_,_,h,d,r⟩ := not_unique q M Y Z hb.le ha
  obtain ⟨φ,t,_,_,x,v⟩ := window q M Y Z hb ha
  exact ⟨_,_,closed q M Y Z hb.le ha le_rfl (by norm_num)
      (Ignition.active b M q.Q le_rfl (by norm_num)),
    closed q M Y Z hb.le ha le_rfl (by norm_num) (stopped b M q.Q),h,d,r,
    ⟨φ,t,x,v _ _⟩,fun c _ he _ hp _ ho hx => bifurcation q M Y Z b a c he hp ho hx⟩

end Kasumi.Onset

namespace Kasumi.Onset
open General Coupled MeasureTheory Set Ignition Ignition.Piecewise
open General.Axial

variable (q : Shock.Strength) (M Y Z : ℝ) {b a δ : ℝ} {z y : Active.Mixed}

/-- Physical equality uses the closures of the open cells. Extensions
to the wrong side of a discontinuity are not compared. -/
def SameSite (z y : Active.Mixed) (c : Bool) (x : X) :=
  z.input c x = y.input c x ∧ ∀ i,
    traceAt (z.field c i) x (z.entropy c i x) = traceAt (y.field c i) x (y.entropy c i x) ∧
    (z.field c i).F x = (y.field c i).F x ∧
    (z.field c i).pressure x = (y.field c i).pressure x ∧
    (z.field c i).τ x = (y.field c i).τ x

def SameFuture (z y : Active.Mixed) :=
  z.geo = y.geo ∧ z.mode = y.mode ∧ z.phase = y.phase ∧ z.transfer = y.transfer ∧
    (∀ c i, (z.field c i).W = (y.field c i).W) ∧
    ∀ c, ∀ x ∈ closure (z.geo.cell c), 0 ≤ x 0 → SameSite z y c x

theorem actual_region (b a : ℝ) (c : Bool) :
    region (background q M Y Z b a).geo c = closure ((background q M Y Z b a).geo.cell c) := by
  let g := (background q M Y Z b a).geo
  have ho : IsOpen (g.cell c) := MovingGraph.cells_open (Shock.plane (M-q.Q)) c
  ext x
  constructor
  · intro h
    apply Metric.mem_closure_iff.mpr
    intro r hr
    obtain ⟨u,hu,hr'⟩ := nonempty_of_measure_ne_zero (h r hr).ne'
    exact ⟨u,hu,by rwa [dist_comm,← Metric.mem_ball]⟩
  intro h r hr
  have ha := mem_closure_iff.mp h _ Metric.isOpen_ball (Metric.mem_ball_self hr)
  rw [inter_comm]
  exact (Metric.isOpen_ball.inter ho).measure_pos volume ha

theorem extract (vz : Closed q M Y Z b a δ z) (vy : Closed q M Y Z b a δ y)
    {c : Bool} {x : X} (hl : (z.field c liquid).e x = (y.field c liquid).e x)
    (hh : (z.field c solid).e x = (y.field c solid).e x) : SameSite z y c x := by
  constructor
  · obtain ⟨l₁,h₁,j₁⟩ := vz.feedback c x
    obtain ⟨l₂,h₂,j₂⟩ := vy.feedback c x
    have h : exchange b M q.Q δ z liquid solid c x = exchange b M q.Q δ y liquid solid c x :=
      by unfold exchange; rw [hl,hh]
    funext i
    by_cases hi : i=liquid
    · rw [hi,l₁,l₂,h]
    by_cases hj : i=solid
    · rw [hj,h₁,h₂,h]
    exact (j₁ i hi hj).trans (j₂ i hi hj).symm
  intro i
  by_cases hi : i=liquid ∨ i=solid
  · have e : (z.field c i).e x = (y.field c i).e x := by
      rcases hi with rfl|rfl
      · exact hl
      exact hh
    rw [vz.caloric c i hi x,vy.caloric c i hi x,e,vz.rows.mechanics c i hi,vy.rows.mechanics c i hi]
    simp only [traceAt,e,and_self]
    exact ⟨rfl,trivial⟩
  push_neg at hi
  rw [(vz.fixed c i hi.1 hi.2).1,(vy.fixed c i hi.1 hi.2).1,
    (vz.fixed c i hi.1 hi.2).2,(vy.fixed c i hi.1 hi.2).2]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem reduce (vz : Closed q M Y Z b a δ z) (vy : Closed q M Y Z b a δ y)
    (h : ∀ c, ∀ x ∈ region (background q M Y Z b a).geo c, 0 ≤ x 0 →
      (z.field c liquid).e x = (y.field c liquid).e x ∧
      (z.field c solid).e x = (y.field c solid).e x) :
    SameFuture z y := by
  obtain ⟨v₀,v₁,v₂,v₃,v₄,_⟩ := vz.data
  obtain ⟨u₀,u₁,u₂,u₃,u₄,_⟩ := vy.data
  refine ⟨v₀.trans u₀.symm,v₁.trans u₁.symm,v₂.trans u₂.symm,v₃.trans u₃.symm,
    fun c i => (v₄ c i).1.trans (u₄ c i).1.symm,fun c x hx ht => ?_⟩
  rw [vz.rows.geometry,← actual_region] at hx
  have e := h c x hx ht
  exact extract q M Y Z vz vy e.1 e.2

theorem unique (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (vz : Closed q M Y Z b a δ z) (vy : Closed q M Y Z b a δ y) : SameFuture z y := by
  refine reduce q M Y Z vz vy fun c x hx ht => ?_
  have d := (Onset.determined q M Y Z hb ha hd).2
  obtain ⟨l₁,h₁,_⟩ := d _ vz.rows c x hx ht
  obtain ⟨l₂,h₂,_⟩ := d _ vy.rows c x hx ht
  exact ⟨l₁.trans l₂.symm,h₁.trans h₂.symm⟩

theorem complete (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : δ ∈ Ioc (0:ℝ) (1/4)) :
    ∃ z, Closed q M Y Z b a δ z ∧ ∀ y, Closed q M Y Z b a δ y → SameFuture z y :=
  ⟨_,closed q M Y Z hb ha hd.1.le hd.2 (Ignition.active _ _ _ hd.1.le hd.2),
    fun _ y => unique q M Y Z hb ha hd
      (closed q M Y Z hb ha hd.1.le hd.2 (Ignition.active _ _ _ hd.1.le hd.2)) y⟩

end Kasumi.Onset

namespace Kasumi.Onset
open General Coupled MeasureTheory Set Ignition Ignition.Piecewise
open General.Axial
open scoped NNReal

variable (q : Shock.Strength) (M Y Z : ℝ) {b a δ : ℝ} {z y : Active.Mixed}

theorem liquid_congr (u : Active.Mixed) (h : SameFuture u z) (j : SameFuture u y) :
    ∀ x ∈ closure (z.geo.cell false), 0 ≤ x 0 →
      (z.field false liquid).e x = (y.field false liquid).e x := by
  intro x hx ht
  rw [← h.1] at hx
  exact congrArg Face.Trace.thermal (((h.2.2.2.2.2 false x hx ht).2 liquid).1.symm.trans
    ((j.2.2.2.2.2 false x hx ht).2 liquid).1)

def Unique (b a δ : ℝ) :=
  ∃ z, Closed q M Y Z b a δ z ∧ ∀ y, Closed q M Y Z b a δ y → SameFuture z y

theorem onset (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : δ ∈ Icc (0:ℝ) (1/4)) :
    Unique q M Y Z b a δ ↔ 0 < δ := by
  refine ⟨?_,fun h => complete q M Y Z hb ha ⟨h,hd.2⟩⟩
  rintro ⟨u,_,h⟩
  rcases hd.1.eq_or_lt with he|hp
  · subst δ
    have h₁ := h _ (closed q M Y Z hb ha le_rfl (by norm_num)
      (Ignition.active b M q.Q le_rfl (by norm_num)))
    have h₂ := h _ (closed q M Y Z hb ha le_rfl (by norm_num) (stopped b M q.Q))
    have ht : 0 ≤ Shock.event q M 1 0 := by rw [center];exact zero_le_one
    have hv := live q M Y Z b a false
    rw [actual_region] at hv
    have e : ((flow q M Y Z b a 0 (Trigger.path b M q.Q 0)).field false liquid).e
        (Shock.event q M 1) = ((flow q M Y Z b a 0 0).field false liquid).e (Shock.event q M 1) :=
      liquid_congr u h₁ h₂ _ hv ht
    have d := pair q M Y Z b a
    unfold flow trial at e
    rw [(Carrier.cold d _ _ _ _).1,(Carrier.cold d _ _ _ _).1,(front_values q M b 0).1] at e
    norm_num at e
  exact hp

theorem criterion (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : δ ∈ Icc (0:ℝ) (1/4)) :
    Unique q M Y Z b a δ ↔
      ∃ K : ℝ≥0, ∀ x, LipschitzWith K (Trigger.response b M q.Q δ x) := by
  rw [onset q M Y Z hb ha hd]
  refine ⟨fun h => ⟨_,Trigger.sharp_bound b M q.Q h hd.2⟩,?_⟩
  rintro ⟨K,h⟩
  rcases hd.1.eq_or_lt with he|hp
  · subst δ
    have hi : Trigger.speed b M q.Q (Trigger.peak M q.Q) ≠ 0 := by
      rw [Trigger.peak_speed]
      positivity
    exact (Trigger.law_singular b M q.Q hi K (h _)).elim
  exact hp

end Kasumi.Onset

namespace Kasumi.Onset
open General Coupled MeasureTheory Set Ignition Ignition.Piecewise

/-- A terminal value determines all earlier values on the same material
line. The time interval and the shear parameters are arbitrary. -/
def back (d w : ℝ) := Evolve.start (Real.sqrt w-d)

variable {b U Q T : ℝ} {u v : Scalar} {x : X}

theorem back_exact (h : Track b U Q 0 u) (ht : x 0 ∈ Icc (0:ℝ) T) :
    let y := line b U x T
    u x = back (Trigger.amp b U Q y-Trigger.amp b U Q x) (u y) := by
  have r := clock_mono (h.along x) ht.1 (ht.1.trans ht.2) ht.2
  rw [here] at r
  obtain ⟨θ,_,j⟩ := along_value h x
  have k := j _ ht.1
  rw [here] at k
  dsimp only
  rw [k,back,j T (ht.1.trans ht.2),Evolve.start,Evolve.start,Evolve.start,
    Real.sqrt_sq (le_max_right _ _)]
  by_cases a : θ ≤ Trigger.amp b U Q (line b U x T)
  · rw [max_eq_left (sub_nonneg.mpr a)]
    congr 2
    ring
  rw [max_eq_right (by linarith only [a] :
    Trigger.amp b U Q (line b U x T)-θ ≤ 0),
    max_eq_right (by linarith only [a,r] : Trigger.amp b U Q x - θ ≤ 0),
    max_eq_right (by linarith only [r] :
    0 - (Trigger.amp b U Q (line b U x T) - Trigger.amp b U Q x) ≤ 0)]

theorem back_mono {d : ℝ} : Monotone (back d) := by
  intro a b h
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max
    (sub_le_sub (Real.sqrt_le_sqrt h) (le_refl d)) le_rfl) 2

theorem back_gain {d : ℝ} (hd : 0 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |back d a - back d b| ≤ |a-b| := by
  wlog h : b ≤ a generalizing a b
  · rw [abs_sub_comm,abs_sub_comm a]
    exact this hb ha (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr (back_mono h)),abs_of_nonneg (sub_nonneg.mpr h)]
  unfold back Evolve.start
  have h₁ := Real.sq_sqrt ha
  have h₂ := Real.sq_sqrt hb
  have h₃ := Real.sqrt_le_sqrt h
  by_cases k : d ≤ Real.sqrt b
  · rw [max_eq_left (sub_nonneg.mpr k),max_eq_left (sub_nonneg.mpr (k.trans h₃))]
    nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ hd]
  rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge k))]
  by_cases j : d ≤ Real.sqrt a
  · rw [max_eq_left (sub_nonneg.mpr j)]
    have r := pow_le_pow_left₀ (Real.sqrt_nonneg b) (le_of_not_ge k) 2
    nlinarith only [h₁,h₂,r,mul_le_mul_of_nonneg_left j hd]
  rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge j))]
  linarith only [h]

theorem backward (hu : Track b U Q 0 u) (hv : Track b U Q 0 v)
    (ht : x 0 ∈ Icc (0:ℝ) T) :
    let y := line b U x T
    |u x-v x| ≤ |u y-v y| := by
  have h := clock_mono (hu.along x) ht.1 (ht.1.trans ht.2) ht.2
  rw [here] at h
  have t : 0 ≤ line b U x T 0 := (clock b U x T).symm ▸ ht.1.trans ht.2
  dsimp only
  rw [back_exact hu ht,back_exact hv ht]
  exact back_gain (sub_nonneg.mpr h) (track_bound hu le_rfl t).1 (track_bound hv le_rfl t).1

theorem terminal_norm (hu : Track b U Q 0 u) (hv : Track b U Q 0 v) (R : ℝ) :
    (∀ x ∈ Trigger.tube b U Q, |u x-v x| ≤ R) ↔
    ∀ x ∈ Trigger.tube b U Q, x 0 = 1 → |u x-v x| ≤ R := by
  refine ⟨fun h x hx _ => h x hx,fun j x hx => (backward hu hv hx.1).trans ?_⟩
  apply j _ _ (clock _ _ _ _)
  refine ⟨?_,?_⟩
  · rw [clock]
    exact right_mem_Icc.mpr zero_le_one
  rw [keep]
  exact hx.2

end Kasumi.Onset

namespace Kasumi.Onset
open General Coupled MeasureTheory Set Ignition Ignition.Piecewise
open General.Axial

variable (q : Shock.Strength) (M Y Z : ℝ) {b a : ℝ} {z y : Active.Mixed}
    {c : Bool} {x : X}

def gauge (b a : ℝ) (z : Active.Mixed) (c : Bool) (x : X) :=
  Entropy.total z c 0 x - Entropy.total (flow q M Y Z b a 0 0) c 0 x

def measureValue (b a : ℝ) (z : Active.Mixed) (c : Bool) (x : X) :=
  Entropy.raw (base b x) (gauge q M Y Z b a z c x)

theorem trace_density (h : SameSite z y c x) : Entropy.total z c 0 x = Entropy.total y c 0 x := by
  apply Finset.sum_congr rfl
  intro i _
  have j := (h.2 i).1
  have hρ : (z.field c i).ρ x = (y.field c i).ρ x := congrArg Face.Trace.density j
  have hs : z.entropy c i x = y.entropy c i x := congrArg Face.Trace.entropy j
  simp only [Entropy.component,Entropy.specific,Bulk.Field.mass,Fin.cases_zero,zero_div,hρ,hs]

theorem calibrated (hb : 0 ≤ b) (ha : 0 ≤ a) (h : Closed q M Y Z b a 0 z)
    (f : Full (background q M Y Z b a).geo) (hx : x ∈ region (background q M Y Z b a).geo c)
    (ht : 0 ≤ x 0) :
    let m := part f b z liquid x
    gauge q M Y Z b a z c x = Entropy.rise (base b x) m ∧ measureValue q M Y Z b a z c x = m := by
  have k := partition q M Y Z b a
  have s := solution q M Y Z hb ha
  have t := consistent k s
  have d := pair q M Y Z b a
  have h₁ := (two_values t d s h.rows f hx)
  have h₂ := track_bound (trajectory t d s h.rows f) le_rfl ht
  have hm : part f b z liquid x ∈ Icc 0 ((Trigger.amp b M q.Q x)^2) := by
    simpa [Trigger.path,mem_Icc] using h₂
  obtain ⟨w,hw,hv⟩ := (Ignition.attainable b M q.Q x ht).mpr hm
  have y := closed q M Y Z hb ha le_rfl (by norm_num) hw
  have hp : SameSite z (flow q M Y Z b a 0 w) c x := by
    apply extract q M Y Z h y
    · unfold flow trial
      rw [(Carrier.cold d _ _ c x).1,hv]
      exact h₁.1
    unfold flow trial
    rw [(Carrier.hot d _ _ c x).1,hv]
    exact h₁.2.1
  have r : gauge q M Y Z b a z c x = Entropy.read q M Y Z b a 0 w c x := by
    unfold gauge Entropy.read
    rw [trace_density hp]
  unfold measureValue
  rw [r, ← hv]
  exact Entropy.any_law q M Y Z c b a hw le_rfl (by norm_num) ht

theorem decode (hb : 0 ≤ b) (ha : 0 ≤ a) (h : Closed q M Y Z b a 0 z)
    (f : Full (background q M Y Z b a).geo) (hx : 0 ≤ x 0)
    {T : ℝ} (ht : x 0 ≤ T) (k : Bool)
    (hk : line b M x T ∈ closure (z.geo.cell k)) :
    let r := line b M x T
    part f b z liquid x =
      back (Trigger.amp b M q.Q r - Trigger.amp b M q.Q x) (measureValue q M Y Z b a z k r) := by
  rw [h.rows.geometry, ← actual_region] at hk
  have ht' : 0 ≤ line b M x T 0 := by rw [clock];exact hx.trans ht
  have hc := calibrated q M Y Z hb ha h f hk ht'
  have s := solution q M Y Z hb ha
  have ht₁ := trajectory (consistent (partition q M Y Z b a) s)
    (pair q M Y Z b a) s h.rows f
  dsimp only
  rw [hc.2]
  exact back_exact ht₁ ⟨hx,ht⟩

theorem one_slice (hb : 0 ≤ b) (ha : 0 ≤ a) (hz : Closed q M Y Z b a 0 z)
    (hy : Closed q M Y Z b a 0 y) (T : ℝ)
    (readings : ∀ x : X, x 0 = T → ∃ k, x ∈ closure (z.geo.cell k) ∧
      Entropy.total z k 0 x = Entropy.total y k 0 x) :
    ∀ c, ∀ x ∈ closure (z.geo.cell c), x 0 ∈ Icc 0 T → SameSite z y c x := by
  have s := solution q M Y Z hb ha
  have k := partition q M Y Z b a
  have f := fill k s.cover
  have d := pair q M Y Z b a
  have t := consistent k s
  intro c x hx ht
  obtain ⟨i,hi,hj⟩ := readings (line b M x T) (clock _ _ _ _)
  have hi' := hi
  rw [hz.rows.geometry, ← hy.rows.geometry] at hi'
  have hv : part f b z liquid x = part f b y liquid x := by
    rw [decode q M Y Z hb ha hz f ht.1 ht.2 i hi,decode q M Y Z hb ha hy f ht.1 ht.2 i hi']
    unfold measureValue gauge
    rw [hj]
  rw [hz.rows.geometry,← actual_region] at hx
  obtain ⟨u₁,v₁,_⟩ := two_values t d s hz.rows f hx
  obtain ⟨u₂,v₂,_⟩ := two_values t d s hy.rows f hx
  exact extract q M Y Z hz hy (by rw [u₁,u₂,hv]) (by rw [v₁,v₂,hv])

end Kasumi.Onset

namespace Kasumi.Onset
open General Coupled MeasureTheory Set Ignition Ignition.Piecewise
open General.Axial

def place (T : ℝ) (u : Vec) : X := ![T,u 0,u 1,u 2]

theorem continuous_place (T : ℝ) : Continuous (place T) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [place] <;> fun_prop

theorem place_eq {T : ℝ} {x : X} (hx : x 0 = T) : place T ![x 1,x 2,x 3] = x := by
  funext i
  fin_cases i
  · exact hx.symm
  all_goals rfl

theorem off_plane (r : ℝ) : ∀ᵐ u : Vec ∂volume, u 0 ≠ r := by
  apply (measure_zero_iff_ae_nmem (s := {u : Vec | u 0 = r})).mp
  apply Impact.Atlas.null_by_fibres 0 (isClosed_eq (continuous_apply _) continuous_const).measurableSet
  intro v
  simp only [mem_setOf,Impact.Atlas.ins_self,setOf_eq_eq_singleton]
  exact countable_singleton _

variable (q : Shock.Strength) (M Y Z : ℝ) {b a T : ℝ} {z y : Active.Mixed}

def Slice (T ε : ℝ) (z y : Active.Mixed) :=
  ∀ᵐ u : Vec ∂volume, ∀ c, place T u ∈ z.geo.cell c →
    |Entropy.total z c 0 (place T u) - Entropy.total y c 0 (place T u)| ≤ ε

theorem side (b a T : ℝ) :
    ∀ᵐ u : Vec ∂volume, ∃ c, place T u ∈ (background q M Y Z b a).geo.cell c := by
  filter_upwards [off_plane ((M-q.Q)*T)] with u hu
  rcases lt_or_gt_of_ne hu with h|h
  · exact ⟨false, show 0 < (-1:ℝ)*(u 0-(M-q.Q)*T) by linarith⟩
  exact ⟨true, show 0 < (1:ℝ)*(u 0-(M-q.Q)*T) by linarith⟩

def top (T : ℝ) := ((1/4)*T^2/(1+T^2))^2
def sensitivity (b T : ℝ) := Entropy.slope (1+b^2*T) (top T)

theorem top_range (T : ℝ) : top T ∈ Ico (0:ℝ) (1/2) := by
  have h : (1/4)*T^2/(1+T^2) ≤ 1/4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact ⟨sq_nonneg _,(pow_le_pow_left₀ (by positivity) h 2).trans_lt (by norm_num)⟩

theorem sensitivity_pos (b : ℝ) (ht : 0 ≤ T) : 0 < sensitivity b T :=
  Entropy.slope_pos (by positivity) (top_range T)

theorem terminal_range {b U Q : ℝ} {w : Scalar} (h : Track b U Q 0 w) (ht : 0 ≤ T)
    {x : X} (hx : x 0 = T) : w x ∈ Icc 0 (top T) := by
  obtain ⟨hl,hu⟩ := track_bound h le_rfl (ht.trans_eq hx.symm)
  refine ⟨hl,hu.trans ?_⟩
  simp only [Trigger.path,mul_zero,zero_mul,add_zero]
  refine pow_le_pow_left₀ (Trigger.amp_bounds _ _ _ _).1 ?_ 2
  unfold Trigger.amp
  rw [hx]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Trigger.beta_bounds _ _ _ _).2 (sq_nonneg _)) (by positivity)

theorem observed_slice (hb : 0 ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ T)
    (hz : Closed q M Y Z b a 0 z) (hy : Closed q M Y Z b a 0 y)
    (f : Full (background q M Y Z b a).geo) {ε : ℝ} (h : Slice T ε z y) :
    ∀ x : X, x 0 = T →
      sensitivity b T * |part f b z liquid x-part f b y liquid x| ≤ ε := by
  have s := solution q M Y Z hb ha
  have t := consistent (partition q M Y Z b a) s
  have d := pair q M Y Z b a
  have l := trajectory t d s hz.rows f
  have r := trajectory t d s hy.rows f
  let D := fun u => sensitivity b T *
    |part f b z liquid (place T u)-part f b y liquid (place T u)|
  have hc : Continuous D := continuous_const.mul
    (((l.continuous.sub r.continuous).comp (continuous_place T)).abs)
  have h₁ : (fun u => max (D u) ε) =ᵐ[volume] (fun _ => ε) := by
    filter_upwards [side q M Y Z b a T,h] with u hu hr
    obtain ⟨c,hc⟩ := hu
    have hz' := hc
    rw [← hz.rows.geometry] at hz'
    have v := hr c hz'
    have hr' : place T u ∈ region (background q M Y Z b a).geo c := by
      rw [actual_region]
      exact subset_closure hc
    have a₁ := (calibrated q M Y Z hb ha hz f hr' ht).1
    have a₂ := (calibrated q M Y Z hb ha hy f hr' ht).1
    have j := Entropy.bounds (B := base b (place T u)) (base_pos ht) (top_range T).2.le
      (terminal_range r ht (x := place T u) rfl) (terminal_range l ht (x := place T u) rfl)
    rw [← a₁,← a₂,gauge,gauge,sub_sub_sub_cancel_right] at j
    exact max_eq_right (j.1.trans v)
  have hh := Measure.eq_of_ae_eq h₁ (hc.max continuous_const) continuous_const
  intro x hx
  have a := max_eq_right_iff.mp (congrFun hh ![x 1,x 2,x 3])
  unfold D at a
  rwa [place_eq hx] at a

end Kasumi.Onset

namespace Kasumi.Onset
open General Coupled MeasureTheory Set Ignition Ignition.Piecewise
open General.Axial

variable (q : Shock.Strength) (M Y Z : ℝ) {b a T ε : ℝ} {z y : Active.Mixed}

def changeBound (r : ℝ) := (3*Real.sqrt 3/16) * Real.sqrt r

theorem rooted {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.sqrt u - Real.sqrt v| ≤ Real.sqrt |u-v| := by
  wlog h : v ≤ u generalizing u v
  · rw [abs_sub_comm,abs_sub_comm u]
    exact this hv hu (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr h),Real.le_sqrt (abs_nonneg _) (sub_nonneg.mpr h),sq_abs]
  nlinarith only [Real.sq_sqrt hu,Real.sq_sqrt hv,
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg v)]

theorem log_gain {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    |Real.log u-Real.log v| ≤ |u-v| := by
  wlog h : v ≤ u generalizing u v
  · rw [abs_sub_comm,abs_sub_comm u]
    exact this hv hu (le_of_not_ge h)
  have hp := zero_lt_one.trans_le hu
  have hq := zero_lt_one.trans_le hv
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hq h)),abs_of_nonneg (sub_nonneg.mpr h),
    ← Real.log_div hp.ne' hq.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hp hq)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ hq]
  nlinarith only [mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h)]

theorem source_gain {Q : ℝ} {u v : Scalar} (l : Track b M Q 0 u) (r : Track b M Q 0 v)
    {x : X} (ht : 0 ≤ x 0) (h : |u x-v x| ≤ ε) :
    |source b M Q 0 u x - source b M Q 0 v x| ≤ changeBound ε := by
  have h₁ := rooted (track_bound l le_rfl ht).1 (track_bound r le_rfl ht).1
  rw [root_source l ht,root_source r ht,← mul_sub,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul (by linarith only [Trigger.speed_sharp b M Q x])
    (h₁.trans (Real.sqrt_le_sqrt h)) (abs_nonneg _) (by positivity)

theorem slice_bound (hb : 0 ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ T)
    (hz : Closed q M Y Z b a 0 z) (hy : Closed q M Y Z b a 0 y)
    (f : Full (background q M Y Z b a).geo) (h : Slice T ε z y)
    {x : X} (hx : x 0 ∈ Icc (0:ℝ) T) :
    |part f b z liquid x-part f b y liquid x| ≤ ε / sensitivity b T := by
  have s := solution q M Y Z hb ha
  have t := consistent (partition q M Y Z b a) s
  have d := pair q M Y Z b a
  have l := trajectory t d s hz.rows f
  have r := trajectory t d s hy.rows f
  refine (backward l r hx).trans ((le_div_iff₀ (sensitivity_pos b ht)).mpr ?_)
  rw [mul_comm]
  exact observed_slice q M Y Z hb ha ht hz hy f h _ (clock _ _ _ _)

theorem slice_unique (hb : 0 ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ T)
    (hz : Closed q M Y Z b a 0 z) (hy : Closed q M Y Z b a 0 y) (h : Slice T 0 z y) :
    ∀ c, ∀ x ∈ closure (z.geo.cell c), x 0 ∈ Icc 0 T → SameSite z y c x := by
  have s := solution q M Y Z hb ha
  have k := partition q M Y Z b a
  have f := fill k s.cover
  have d := pair q M Y Z b a
  have t := consistent k s
  intro c x hx h₁
  have u := slice_bound q M Y Z hb ha ht hz hy f h h₁
  rw [zero_div,abs_nonpos_iff,sub_eq_zero] at u
  rw [hz.rows.geometry,← actual_region] at hx
  obtain ⟨u₁,v₁,_⟩ := two_values t d s hz.rows f hx
  obtain ⟨u₂,v₂,_⟩ := two_values t d s hy.rows f hx
  exact extract q M Y Z hz hy (by rw [u₁,u₂,u]) (by rw [v₁,v₂,u])

end Kasumi.Onset

namespace Kasumi.Onset
open General Coupled MeasureTheory Set Ignition Ignition.Piecewise
open General.Axial

variable (q : Shock.Strength) (M Y Z : ℝ) {b a T ε : ℝ} {z y : Active.Mixed}

def LocalError (z y : Active.Mixed) (c : Bool) (x : X) (r : ℝ) :=
  ∀ i,
    z.field c i = {(y.field c i) with e := (z.field c i).e} ∧
    |(z.field c i).e x-(y.field c i).e x| ≤ r ∧
    |z.entropy c i x-y.entropy c i x| ≤ r ∧ |z.input c x i-y.input c x i| ≤ changeBound r

theorem local_bound (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hz : Closed q M Y Z b a 0 z) (hy : Closed q M Y Z b a 0 y)
    (f : Full (background q M Y Z b a).geo) {c : Bool} {x : X}
    (hx : x ∈ region (background q M Y Z b a).geo c) (ht : 0 ≤ x 0)
    (h : |part f b z liquid x - part f b y liquid x| ≤ ε) :
    LocalError z y c x ε := by
  have s := solution q M Y Z hb ha
  have t := consistent (partition q M Y Z b a) s
  have d := pair q M Y Z b a
  have l := trajectory t d s hz.rows f
  have r := trajectory t d s hy.rows f
  obtain ⟨u₁,v₁,e₁⟩ := two_values t d s hz.rows f hx
  obtain ⟨u₂,v₂,e₂⟩ := two_values t d s hy.rows f hx
  obtain ⟨p₁,q₁,s₁⟩ := hz.feedback c x
  obtain ⟨p₂,q₂,s₂⟩ := hy.feedback c x
  rw [e₁] at p₁ q₁
  rw [e₂] at p₂ q₂
  have Q := source_gain M l r ht h
  have hj : 1 ≤ base b x := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) ht)
  have j₁ := track_bound l le_rfl ht
  have j₂ := track_bound r le_rfl ht
  have ja := Trigger.path_le b M q.Q (δ := 0) (by norm_num) x
  have hm : 0 ≤ ε := (abs_nonneg _).trans h
  intro i
  by_cases hi : i=liquid ∨ i=solid
  · refine ⟨?_,?_⟩
    · rw [hz.rows.mechanics c i hi,hy.rows.mechanics c i hi]
    rw [hz.caloric c i hi,hy.caloric c i hi]
    rcases hi with rfl|rfl
    · rw [u₁,u₂,p₁,p₂,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
      refine ⟨h,(log_gain (by linarith only [hj,j₁.1]) (by linarith only [hj,j₂.1])).trans ?_,Q⟩
      rwa [add_sub_add_left_eq_sub]
    rw [v₁,v₂,q₁,q₂,add_sub_add_left_eq_sub,sub_sub_sub_cancel_left,sub_sub_sub_cancel_left,
      abs_sub_comm,abs_sub_comm (source b M q.Q 0 (part f b y liquid) x)]
    refine ⟨h,(log_gain (by linarith only [hj,ja,j₁.2]) (by linarith only [hj,ja,j₂.2])).trans ?_,Q⟩
    rwa [add_sub_add_left_eq_sub,sub_sub_sub_cancel_left,abs_sub_comm]
  push_neg at hi
  obtain ⟨a₁,b₁⟩ := hz.fixed c i hi.1 hi.2
  obtain ⟨a₂,b₂⟩ := hy.fixed c i hi.1 hi.2
  rw [a₁,a₂,b₁,b₂,s₁ i hi.1 hi.2,s₂ i hi.1 hi.2,sub_self,sub_self,sub_self,abs_zero]
  exact ⟨rfl,hm,hm,by unfold changeBound;positivity⟩

theorem resolved (hb : 0 ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ T)
    (hz : Closed q M Y Z b a 0 z) (hy : Closed q M Y Z b a 0 y) (h : Slice T ε z y) :
    ∀ c, ∀ x ∈ closure (z.geo.cell c), x 0 ∈ Icc 0 T →
      LocalError z y c x (ε / sensitivity b T) := by
  have f := fill (partition q M Y Z b a) (solution q M Y Z hb ha).cover
  intro c x hx hd
  rw [hz.rows.geometry,← actual_region] at hx
  exact local_bound q M Y Z hb ha hz hy f hx hd.1 (slice_bound q M Y Z hb ha ht hz hy f h hd)

end Kasumi.Onset

end

#print axioms Kasumi.Onset.closed
#print axioms Kasumi.Onset.included
#print axioms Kasumi.Onset.sharp_region
#print axioms Kasumi.Onset.sharp_radius
#print axioms Kasumi.Onset.obstruction
#print axioms Kasumi.Onset.actual_region
#print axioms Kasumi.Onset.extract
#print axioms Kasumi.Onset.reduce
#print axioms Kasumi.Onset.unique
#print axioms Kasumi.Onset.complete
#print axioms Kasumi.Onset.liquid_congr
#print axioms Kasumi.Onset.onset
#print axioms Kasumi.Onset.criterion
#print axioms Kasumi.Onset.back_exact
#print axioms Kasumi.Onset.back_mono
#print axioms Kasumi.Onset.back_gain
#print axioms Kasumi.Onset.backward
#print axioms Kasumi.Onset.terminal_norm
#print axioms Kasumi.Onset.trace_density
#print axioms Kasumi.Onset.calibrated
#print axioms Kasumi.Onset.decode
#print axioms Kasumi.Onset.one_slice
#print axioms Kasumi.Onset.continuous_place
#print axioms Kasumi.Onset.place_eq
#print axioms Kasumi.Onset.off_plane
#print axioms Kasumi.Onset.side
#print axioms Kasumi.Onset.top_range
#print axioms Kasumi.Onset.sensitivity_pos
#print axioms Kasumi.Onset.terminal_range
#print axioms Kasumi.Onset.observed_slice
#print axioms Kasumi.Onset.rooted
#print axioms Kasumi.Onset.log_gain
#print axioms Kasumi.Onset.source_gain
#print axioms Kasumi.Onset.slice_bound
#print axioms Kasumi.Onset.slice_unique
#print axioms Kasumi.Onset.local_bound
#print axioms Kasumi.Onset.resolved
