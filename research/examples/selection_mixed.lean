import selection_rows
import selection_weak_sign
import onset_slab

/-! The eleven-constituent shock. Two independent continuous temperature
increments, all component equations, prescribed mechanics, strict entropy,
all eight heat entries and recovery by admissible approximations. -/
noncomputable section

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

open General.Axial Onset

variable {q : Shock.Strength} {M Y Z a : ℝ} {J φ : Scalar} {F : Response}
  {d e : Delays} {z : Active.Mixed}


def induced (q : Shock.Strength) (M Y Z b a : ℝ) (F : Response) (w : Scalar) :=
  shifted q M Y Z b a w (applied b F w)

structure Profile (b U Q : ℝ) (F : Response) (w : Scalar) : Prop where
  law : ContinuousLaw F
  weak : WeakIVP b U F w
  data : ∀ x : X, x 0 = 0 ∨ Trigger.wall b U Q x → w x = 0 ∧ applied b F w x = 0
  bound : ∀ x : X, 0 ≤ x 0 → w x ∈ Icc (0:ℝ) (1/2) ∧ 0 ≤ applied b F w x

theorem profile_limit (h : WeakIVP b U (Trigger.law b U Q 0) w) :
    Profile b U Q (Trigger.law b U Q 0) w := by
  obtain ⟨p,⟨hp,rfl⟩,_⟩ := both_complete h
  refine ⟨Trigger.law_continuous _ _ _ _,h,fun x hx => ⟨?_,?_⟩,?_⟩
  · unfold both splice
    split
    · exact hold_zero b U Q hp.1 hx
    · exact hold_zero b U Q hp.2 hx
  · exact Trigger.law_trace _ _ _ _ hx _ _
  intro x hx
  have he := hold_bounds b U Q hp.1 x
  have h₀ : both b U Q p x ∈ Icc (0:ℝ) (1/2) := by
    rw [both_forward b U Q p x hx]
    exact ⟨he.1,he.2.trans (by norm_num)⟩
  refine ⟨h₀,?_⟩
  change 0 ≤ Ignition.source b U Q 0 (both b U Q p) x
  rw [Ignition.scalar]
  exact Ignition.current_nonnegative _ _ (Trigger.speed_nonneg _ _ _ hx)

theorem profile_device (b U Q : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/8) (h : bracketing δ d e) :
    Profile b U Q (device b U Q δ e) (trajectory b U Q δ e) := by
  refine ⟨device_cont _ _ _ hd h,device_weak _ _ _ hd hu h,fun x hx => ?_,fun x hx => ?_⟩
  · unfold applied rhs device trajectory splice
    split
    · exact ⟨path_trace _ _ _ hd (fun y => (h.1.1 y).1) hx,law_trace _ _ _ _ _ hx _ _⟩
    · exact ⟨path_trace _ _ _ hd (fun y => (h.2.1 y).1) hx,law_trace _ _ _ _ _ hx _ _⟩
  have hp := path_cap b U Q hd hu (fun y => (h.1.1 y).1) x
  unfold applied rhs device trajectory
  rw [splice_right _ _ hx,splice_right _ _ hx]
  exact ⟨⟨hp.1,hp.2.trans (by norm_num)⟩,law_nonneg _ _ _ hd (fun y => (h.1.1 y).1) hx _ _⟩

theorem ambient_background (q : Shock.Strength) (M Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) :
    Ambient (background q M Y Z b a) :=
  ⟨Onset.solution q M Y Z hb ha,zones _ _ _ _ _ _,Onset.measurable _ _ _ _ _ _⟩

theorem ambient_pair (Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (h : Profile b M q.Q F w) :
    Individual (background q M Y Z b a) liquid solid b F w (fun x => 1-w x) :=
  (rows_iff (pair _ _ _ _ _ _) (ambient_background _ _ _ _ hb ha) h.law).mpr ⟨h.weak,rfl⟩

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

open General.Axial Onset

variable {q : Shock.Strength} {M Y Z a : ℝ} {J φ : Scalar} {F : Response}
  {d e : Delays} {z : Active.Mixed}


theorem induced_data (Y Z a : ℝ) (h : Profile b M q.Q F w) :
    Same q M b (induced q M Y Z b a F w) (flow q M Y Z b a 0 0) := by
  refine ⟨rfl,rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl,rfl⟩,fun x hx c i => ?_⟩
  have hw : w x = (0 : Scalar) x := (h.data x hx).1
  have he : applied b F w x = Ignition.source b M q.Q 0 0 x :=
    (h.data x hx).2.trans (Trigger.law_trace b M q.Q 0 hx _ _).symm
  obtain ⟨s,f,u,_,j,_⟩ := Carrier.coincide (background q M Y Z b a) liquid solid hw he c i
  exact ⟨s,f,u,j⟩

theorem induced_warm (Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (h : Profile b M q.Q F w)
    (c : Bool) (i : Species) (x : X) (ht : 0 ≤ x 0) :
    0 < ((induced q M Y Z b a F w).field c i).e x := by
  have hx := warm_half b ht (h.bound x ht).1
  have d := pair q M Y Z b a
  unfold induced shifted
  by_cases hl : i = liquid
  · rw [hl,(Carrier.cold d _ _ c x).1]
    exact hx.1
  by_cases hh : i = solid
  · rw [hh,(Carrier.hot d _ _ c x).1]
    exact hx.2
  rw [(Carrier.unchanged _ _ _ _ hl hh).1]
  exact Onset.warm q M Y Z hb ha c i x ht

def Feedback (p z : Active.Mixed) (F : Response) :=
  ∀ c x, let j := F x ((z.field c liquid).e x) ((z.field c solid).e x)
         z.input c x liquid = p.input c x liquid + j ∧
         z.input c x solid = p.input c x solid - j ∧
         ∀ i, i ≠ liquid → i ≠ solid → z.input c x i = p.input c x i

theorem induced_feedback (q : Shock.Strength) (M Y Z b a : ℝ) (F : Response) (w : Scalar) :
    Feedback (background q M Y Z b a) (induced q M Y Z b a F w) F := by
  intro c x
  have d := pair q M Y Z b a
  dsimp only [induced,shifted]
  rw [(Carrier.cold d _ _ c x).1,(Carrier.hot d _ _ c x).1]
  exact ⟨(Carrier.cold d _ _ c x).2.1,(Carrier.hot d _ _ c x).2.1,
    fun _ hl hh => (Carrier.unchanged _ _ _ _ hl hh).2.2 _⟩

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

open General.Axial Onset

variable {q : Shock.Strength} {M Y Z a : ℝ} {J φ : Scalar} {F : Response}
  {d e : Delays} {z : Active.Mixed}


/-- Two independently variable energies on prescribed mechanics.
Every balance is imposed on the actual currents of the joint flow. -/
def mixture (q : Shock.Strength) (M Y Z b a : ℝ) (F : Response) (w v : Scalar) :=
  joint (background q M Y Z b a) liquid solid b F w v

structure Distributional (q : Shock.Strength) (M Y Z b a : ℝ) (F : Response)
    (w v : Scalar) : Prop where
  rows : Individual (background q M Y Z b a) liquid solid b F w v
  common : Same q M b (mixture q M Y Z b a F w v) (flow q M Y Z b a 0 0)
  law : Feedback (background q M Y Z b a) (mixture q M Y Z b a F w v) F
  temperature : ∀ c i (x : X), 0 ≤ x 0 → 0 < ((mixture q M Y Z b a F w v).field c i).e x
  piola : Compatible (mixture q M Y Z b a F w v)
  inputs : ∀ c, ∀ᵐ x ∂volume.restrict ((background q M Y Z b a).geo.cell c),
    ∑ i, (mixture q M Y Z b a F w v).input c x i = 0
  weak : ∀ φ, Test univ φ → WeakSystem (mixture q M Y Z b a F w v) φ
  heat : ∀ φ, Test univ φ → FiniteHeat (mixture q M Y Z b a F w v) φ ∧ ∀ D,
    let z := mixture q M Y Z b a F w v
    ∑ i, z.eight φ D i = D.stopped + z.outflow φ - z.reversible φ
  entropy : let z := mixture q M Y Z b a F w v
            PositiveAction z.geo (Onset.Entropy.total z)

theorem induced_heat (q : Shock.Strength) (M Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (w J : Scalar) (t : Test univ φ) :
    let z := shifted q M Y Z b a w J
    FiniteHeat z φ ∧ ∀ D, ∑ i, z.eight φ D i = D.stopped + z.outflow φ - z.reversible φ := by
  have d := pair q M Y Z b a
  have r := Onset.admissible q M Y Z hb ha t
  refine ⟨Carrier.finite d w J r.finite,fun D => ?_⟩
  dsimp only [shifted]
  rw [Carrier.eight d r.localLaws r.test,Carrier.outflow d r.localLaws r.test,Carrier.reversible d]
  exact eight_balance r.localLaws r.test r.finite D

theorem induced_system (Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (h : Profile b M q.Q F w) :
    Distributional q M Y Z b a F w (fun x => 1-w x) := by
  have d := pair q M Y Z b a
  have p := Onset.solution q M Y Z hb ha
  refine ⟨ambient_pair Y Z hb ha h,induced_data Y Z a h,induced_feedback _ _ _ _ _ _ _ _,
    induced_warm Y Z hb ha h,?_,?_,fun _ t => Carrier.weak_blind d
      (Onset.admissible q M Y Z hb ha t) w (applied b F w),
    fun _ t => induced_heat q M Y Z hb ha w (applied b F w) t,?_⟩
  · obtain ⟨ψ,he,_⟩ := Active.sample q M Y Z 1 one_pos
    exact Carrier.compatible liquid solid w (applied b F w)
      (Onset.admissible q M Y Z hb ha he.test).traces
  · intro c
    filter_upwards [p.interior c] with x hx
    exact (Carrier.exchange_sum _ liquid solid w (applied b F w) c x).trans hx.energy
  · exact fun _ t => weak_entropy_test Y Z hb ha h.weak.1
      (applied_continuous b h.law h.weak.1) h.weak.2.2 h.bound t.test t.future t.nonneg

theorem full_reduction (hb : 0 ≤ b) (ha : 0 ≤ a) (hf : ContinuousLaw F)
    (h : Distributional q M Y Z b a F w v) :
    WeakIVP b M F w ∧ v = fun x => 1-w x :=
  (rows_iff (pair q M Y Z b a) (ambient_background q M Y Z hb ha) hf).mp h.rows

theorem full_limit_iff (q : Shock.Strength) (M Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) :
    Distributional q M Y Z b a (Trigger.law b M q.Q 0) w v ↔
      WeakIVP b M (Trigger.law b M q.Q 0) w ∧ v = fun x => 1-w x := by
  refine ⟨full_reduction hb ha (Trigger.law_continuous _ _ _ _),?_⟩
  rintro ⟨hw,rfl⟩
  exact induced_system Y Z hb ha (profile_limit hw)

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

open General.Axial Onset

variable {q : Shock.Strength} {M Y Z a : ℝ} {J φ : Scalar} {F : Response}
  {d e : Delays} {z : Active.Mixed}


theorem distributional_classification (q : Shock.Strength) (M Y Z : ℝ)
    (hb : 0 ≤ b) (ha : 0 ≤ a) :
    Distributional q M Y Z b a (Trigger.law b M q.Q 0) w v ↔
      ∃! d : Delays, Valid d ∧ w = both b M q.Q d ∧ v = fun x => 1-both b M q.Q d x := by
  rw [full_limit_iff q M Y Z hb ha]
  constructor
  · rintro ⟨hw,rfl⟩
    obtain ⟨d,⟨h,rfl⟩,u⟩ := both_complete hw
    exact ⟨d,⟨h,rfl,rfl⟩,fun e he => u e ⟨he.1,he.2.1⟩⟩
  rintro ⟨d,⟨h,rfl,rfl⟩,_⟩
  exact ⟨both_weak b M q.Q h,rfl⟩

theorem unique_pair (q : Shock.Strength) (M Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hd : 0 < δ) (hu : δ ≤ 1/8) (h : bracketing δ d e) :
    ∃! p : Scalar × Scalar, Distributional q M Y Z b a (device b M q.Q δ e) p.1 p.2 := by
  have f := profile_device b M q.Q hd hu h
  let w := trajectory b M q.Q δ e
  refine ⟨(w,fun x => 1-w x),induced_system Y Z hb ha f,?_⟩
  rintro ⟨v,u⟩ hz
  obtain ⟨hw,hv⟩ := full_reduction hb ha f.law hz
  change u = fun x => 1-v x at hv
  have j : v = w := weak_unique f.law (device_regular _ _ _ hd hu h) hw f.weak
  exact Prod.ext j (by simpa only [j] using hv)

theorem classical_approximation (q : Shock.Strength) (M Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hd : 0 < δ) (hu : δ ≤ 1/8) (h : bracketing δ d e) (t : Test univ φ) :
    Admissible (induced q M Y Z b a (device b M q.Q δ e) (trajectory b M q.Q δ e)) φ :=
  Carrier.admissible (pair _ _ _ _ _ _) (Onset.admissible q M Y Z hb ha t)
    (trajectory_smooth b M q.Q hd hu h)
    (fun _ => Eventually.of_forall (trajectory_rate b M q.Q hd hu h))

theorem mechanical_event (q : Shock.Strength) (M Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hM : 0 ≤ M) (F : Response) (w : Scalar) (t : ℝ) :
    let z := induced q M Y Z b a F w
    let x := Shock.event q M t
    let f := z.field false gas
    Shock.mach f (z.entropy false gas) x = M ∧
    (f.v x 0 - (M-q.Q)) / Shock.sound (f.ρ x) (z.entropy false gas x) = q.Q ∧
    Shock.curl f x = ![0,Y,Z] ∧ Shock.curl (z.field true gas) x = ![0,Y/q.R,Z/q.R] ∧
    z.shock (Shock.axis t) = q.loss :=
  Onset.event q M Y Z hb ha hM 0 w t

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

open General.Axial Onset

variable {q : Shock.Strength} {M Y Z a : ℝ} {J φ : Scalar} {F : Response}
  {d e : Delays} {z : Active.Mixed}


theorem mechanical_solid (q : Shock.Strength) (M Y Z b a : ℝ) (F : Response)
    (w : Scalar) (c : Bool) (t : ℝ) (A : Vec) :
    let f := (induced q M Y Z b a F w).field c solid
    let m := Evolve.Moving.distortion b M
    let x : X := ![t,m t A 0,m t A 1,m t A 2]
    HasDerivAt (fun s => m s A) (f.v x) t ∧
    Evolve.Solid.gradient m t A = f.F x ∧ jac (f.F x) = 1 ∧ (0 < t → 0 < b → f.F x 0 1 ≠ 0) :=
  Onset.material q M Y Z b a 0 w c t A

theorem joint_window (q : Shock.Strength) (M Y Z : ℝ) (hb : 0 < b) (ha : 0 ≤ a) :
    ∃ φ, Test univ φ ∧ (∀ x, 0 ≤ φ x) ∧ tsupport φ ⊆ Active.region q M ∧
      φ (Shock.event q M 1) = 1 ∧
      ∀ F w D i, physical i → 0 < (induced q M Y Z b a F w).eight φ D i := by
  obtain ⟨ψ,t,hn,hr,hx,he⟩ := Onset.window q M Y Z hb ha
  exact ⟨ψ,t,hn,hr,hx,fun _ w D i hi => he 0 w D i hi⟩

theorem invariants (q : Shock.Strength) (M Y Z b a : ℝ) (F G : Response)
    (w v : Scalar) (φ : Scalar) :
    let z := induced q M Y Z b a F w
    let y := induced q M Y Z b a G v
    z.snapshot = y.snapshot ∧ z.compression = y.compression ∧ z.drag = y.drag ∧
      z.visc = y.visc ∧ z.press = y.press ∧ z.shock = y.shock ∧ z.slip = y.slip ∧
      ∀ D, z.eight φ D = y.eight φ D := by
  have p := pair q M Y Z b a
  obtain ⟨u,l,k⟩ := Carrier.sheets p w (applied b F w)
  obtain ⟨u',l',k'⟩ := Carrier.sheets p v (applied b G v)
  refine ⟨Carrier.snapshot p _ _ _ _,rfl,rfl,rfl,u.trans u'.symm,l.trans l'.symm,
    k.trans k'.symm,?_⟩
  intro D
  dsimp only [induced,shifted]
  rw [Flow.eight,Flow.eight,l,l',k,k']
  rw [Flow.growth,Flow.growth,Flow.term,Flow.term,Carrier.thermal_sum p,Carrier.thermal_sum p]
  rfl

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

open General.Axial Onset

variable {q : Shock.Strength} {M Y Z a : ℝ} {J φ : Scalar} {F : Response}
  {d e : Delays} {z : Active.Mixed}


open Ignition.Piecewise

theorem piecewise_weak (hb : 0 ≤ b) (ha : 0 ≤ a) (hz : Closed q M Y Z b a δ z)
    (f : Full (background q M Y Z b a).geo) :
    WeakIVP b M (Trigger.law b M q.Q δ) (part f b z liquid) := by
  have s := Onset.solution q M Y Z hb ha
  have d := pair q M Y Z b a
  have t := consistent (partition q M Y Z b a) s
  refine (weak_iff (Trigger.law_continuous _ _ _ _)).mpr
    ⟨part_cont t d hz.rows f (.inl rfl),fun _ hx => (initial_pair t d hz.rows f hx).1,?_⟩
  intro x r
  have j := (pair_rate t d s hz.rows f x r).1
  unfold Ignition.Piecewise.transfer at j
  rw [sum_law t d s hz.rows f] at j
  exact j

def EqualField (z p : Active.Mixed) (c : Bool) (x : X) :=
  ∀ i, z.field c i = {(p.field c i) with e := (z.field c i).e} ∧
    (z.field c i).e x = (p.field c i).e x ∧
    z.entropy c i x = p.entropy c i x ∧ z.input c x i = p.input c x i

theorem projection (hb : 0 ≤ b) (ha : 0 ≤ a) (hz : Closed q M Y Z b a δ z)
    (f : Full (background q M Y Z b a).geo) (c : Bool) (x : X)
    (hx : x ∈ closure (z.geo.cell c)) :
    EqualField z (flow q M Y Z b a δ (part f b z liquid)) c x := by
  have s := Onset.solution q M Y Z hb ha
  have d := pair q M Y Z b a
  have t := consistent (partition q M Y Z b a) s
  rw [hz.rows.geometry,← actual_region] at hx
  obtain ⟨u,v,j⟩ := two_values t d s hz.rows f hx
  obtain ⟨l,h,r⟩ := hz.feedback c x
  rw [j] at l h
  unfold flow Ignition.trial
  intro i
  by_cases hl : i=liquid
  · subst i
    refine ⟨hz.rows.mechanics _ _ (.inl rfl),?_,?_,?_⟩
    · exact u.trans (Carrier.cold d _ _ _ _).1.symm
    · rw [hz.caloric _ _ (.inl rfl),u,(Carrier.cold d _ _ _ _).2.2]
      rfl
    · exact l.trans (Carrier.cold d _ _ _ _).2.1.symm
  by_cases hh : i=solid
  · subst i
    refine ⟨hz.rows.mechanics _ _ (.inr rfl),?_,?_,?_⟩
    · exact v.trans (Carrier.hot d _ _ _ _).1.symm
    · rw [hz.caloric _ _ (.inr rfl),v,(Carrier.hot d _ _ _ _).2.2]
      rfl
    · exact h.trans (Carrier.hot d _ _ _ _).2.1.symm
  rw [(hz.fixed c i hl hh).1,(hz.fixed c i hl hh).2,r i hl hh,
    (Carrier.unchanged _ _ _ _ hl hh).1,(Carrier.unchanged _ _ _ _ hl hh).2.1,
    (Carrier.unchanged _ _ _ _ hl hh).2.2]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

open General.Axial Onset

variable {q : Shock.Strength} {M Y Z a : ℝ} {J φ : Scalar} {F : Response}
  {d e : Delays} {z : Active.Mixed}


def SiteBound (z p : Active.Mixed) (c : Bool) (x : X) (r s : ℝ) :=
  ∀ i, z.field c i = {(p.field c i) with e := (z.field c i).e} ∧
    |(z.field c i).e x-(p.field c i).e x| ≤ r ∧
    |z.entropy c i x-p.entropy c i x| ≤ r ∧ |z.input c x i-p.input c x i| ≤ s

theorem site_congr {y p : Active.Mixed} {c : Bool} (hz : EqualField z y c x)
    (hy : SiteBound y p c x r s) : SiteBound z p c x r s := by
  intro i
  obtain ⟨a,e,h,j⟩ := hz i
  obtain ⟨d,u,v,g⟩ := hy i
  refine ⟨?_,e.symm ▸ u,?_,?_⟩
  · rw [a,d]
  · rw [h]
    exact v
  · rw [j]
    exact g

theorem site_estimate (q : Shock.Strength) (M Y Z a : ℝ)
    {K : Scalar} (c : Bool) (hx : 0 ≤ x 0)
    (hw : w x ∈ Icc (0:ℝ) (1/2)) (hv : v x ∈ Icc (0:ℝ) (1/2))
    (e : |w x-v x| ≤ r) (g : |J x-K x| ≤ s) :
    SiteBound (shifted q M Y Z b a w J) (shifted q M Y Z b a v K) c x r s := by
  have hp : 1 ≤ 1+b^2*x 0 := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hx)
  have d := pair q M Y Z b a
  unfold shifted
  intro i
  refine ⟨rfl,?_⟩
  by_cases hl : i=liquid
  · subst i
    obtain ⟨u,j,t⟩ := Carrier.cold d w J c x
    obtain ⟨u',j',t'⟩ := Carrier.cold d v K c x
    rw [u,u',j,j',t,t',add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
    refine ⟨e,?_,g⟩
    exact (Onset.log_gain (hp.trans (le_add_of_nonneg_right hw.1))
      (hp.trans (le_add_of_nonneg_right hv.1))).trans (by rw [add_sub_add_left_eq_sub]; exact e)

  by_cases hh : i=solid
  · subst i
    obtain ⟨u,j,t⟩ := Carrier.hot d w J c x
    obtain ⟨u',j',t'⟩ := Carrier.hot d v K c x
    rw [u,u',j,j',t,t',add_sub_add_left_eq_sub,sub_sub_sub_cancel_left,
      sub_sub_sub_cancel_left,abs_sub_comm (v x),abs_sub_comm (K x)]
    refine ⟨e,?_,g⟩
    apply (Onset.log_gain (hp.trans (le_add_of_nonneg_right
      (sub_nonneg.mpr (hw.2.trans (by norm_num)))))
      (hp.trans (le_add_of_nonneg_right (sub_nonneg.mpr (hv.2.trans (by norm_num)))))).trans
    rwa [add_sub_add_left_eq_sub,sub_sub_sub_cancel_left,abs_sub_comm]
  obtain ⟨u,j,t⟩ := Carrier.unchanged (background q M Y Z b a) w J c hl hh
  obtain ⟨u',j',t'⟩ := Carrier.unchanged (background q M Y Z b a) v K c hl hh
  rw [u,u',j,j',t,t']
  simp only [sub_self,abs_zero]
  exact ⟨(abs_nonneg _).trans e,(abs_nonneg _).trans e,(abs_nonneg _).trans g⟩

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

open General.Axial Onset

variable {q : Shock.Strength} {M Y Z a : ℝ} {J φ : Scalar} {F : Response}
  {d e : Delays} {z : Active.Mixed}


def approximant (q : Shock.Strength) (M Y Z b a δ : ℝ) (e : Delays) :=
  induced q M Y Z b a (device b M q.Q δ e) (trajectory b M q.Q δ e)

structure Approximation (q : Shock.Strength) (M Y Z b a : ℝ) (z : Active.Mixed)
    (δ : ℝ) (e : Delays) : Prop where
  wellposed : ∃! s : Scalar × Scalar, Distributional q M Y Z b a (device b M q.Q δ e) s.1 s.2
  exact : Distributional q M Y Z b a (device b M q.Q δ e) (trajectory b M q.Q δ e)
    (fun x => 1-trajectory b M q.Q δ e x)
  classical : ∀ φ, Test univ φ → Admissible (approximant q M Y Z b a δ e) φ
  kinetics : ∀ x u v, |device b M q.Q δ e x u v - Trigger.law b M q.Q 0 x u v| ≤ lawRadius δ
  fields : ∀ c, ∀ x ∈ closure (z.geo.cell c), 0 ≤ x 0 →
    SiteBound z (approximant q M Y Z b a δ e) c x (δ/2) (supplyTolerance δ)

theorem state_control (q : Shock.Strength) (M Y Z b a : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/8)
    (hc : Valid d) (h : bracketing δ d e) (c : Bool) (ht : 0 ≤ x 0) :
    SiteBound (flow q M Y Z b a 0 (both b M q.Q d)) (approximant q M Y Z b a δ e)
      c x (δ/2) (supplyTolerance δ) := by
  have h₁ := profile_limit (both_weak b M q.Q hc)
  have h₂ := profile_device b M q.Q hd hu h
  have f := history_error b M q.Q hd hc h x
  have g := transfer_error b M q.Q hd hu hc h x
  rw [abs_sub_comm] at f g
  exact site_estimate q M Y Z a c ht (h₁.bound x ht).1 (h₂.bound x ht).1 f g

theorem comparison (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 < δ) (hu : δ ≤ 1/8)
    (hc : Valid d) (h : bracketing δ d e)
    (ht : ∀ c, ∀ x ∈ closure (z.geo.cell c), EqualField z (flow q M Y Z b a 0 (both b M q.Q d)) c x) :
    Approximation q M Y Z b a z δ e := by
  refine ⟨unique_pair q M Y Z hb ha hd hu h,
    induced_system Y Z hb ha (profile_device _ _ _ hd hu h),
    fun _ t => classical_approximation _ _ _ _ hb ha hd hu h t,fun x u v =>
    device_error b M q.Q hd h (x,u,v),?_⟩
  exact fun c _ hx hv => site_congr (ht c _ hx) (state_control _ _ _ _ _ _ hd hu hc h c hv)

theorem recover_distributional (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hz : Distributional q M Y Z b a (Trigger.law b M q.Q 0) w v) :
    ∃ H : ℝ → Delays, ∀ δ > 0, δ ≤ 1/8 →
      Approximation q M Y Z b a (mixture q M Y Z b a (Trigger.law b M q.Q 0) w v) δ (H δ) := by
  obtain ⟨d,⟨hc,rfl,rfl⟩,_⟩ := (distributional_classification q M Y Z hb ha).mp hz
  obtain ⟨H,h⟩ := choose_delays hc
  exact ⟨H,fun δ hd hu => comparison hb ha hd hu hc (h δ hd)
    fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl⟩⟩

theorem recover_closed (hb : 0 ≤ b) (ha : 0 ≤ a) (hz : Closed q M Y Z b a 0 z) :
    ∃ H : ℝ → Delays, ∀ δ > 0, δ ≤ 1/8 → Approximation q M Y Z b a z δ (H δ) := by
  have f := Ignition.Piecewise.fill (partition q M Y Z b a) (Onset.solution q M Y Z hb ha).cover
  obtain ⟨d,⟨hc,he⟩,_⟩ := both_complete (piecewise_weak hb ha hz f)
  obtain ⟨H,h⟩ := choose_delays hc
  refine ⟨H,fun δ hd hu => comparison hb ha hd hu hc (h δ hd) ?_⟩
  rw [← he]
  exact projection hb ha hz f

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

open General.Axial Onset

variable {q : Shock.Strength} {M Y Z a : ℝ} {J φ : Scalar} {F : Response}
  {d e : Delays} {z : Active.Mixed}


def MixedLimit (q : Shock.Strength) (M Y Z b a : ℝ) (w v : Scalar) :=
  ∃ (L : ℝ → Response) (W V : ℝ → Scalar),
    (∀ᶠ δ in 𝓝[>] (0:ℝ), ContinuousLaw (L δ) ∧
      Distributional q M Y Z b a (L δ) (W δ) (V δ)) ∧
    TendstoLocallyUniformly (fun δ => Flat (L δ)) (Flat (Trigger.law b M q.Q 0)) (𝓝[>] 0) ∧
    TendstoLocallyUniformly W w (𝓝[>] 0) ∧ TendstoLocallyUniformly V v (𝓝[>] 0)

def StrongRecovery (q : Shock.Strength) (M Y Z b a : ℝ) (w v : Scalar) :=
  ∃ H : ℝ → Delays,
    let W δ := trajectory b M q.Q δ (H δ)
    let V δ x := 1-W δ x
    let L δ := device b M q.Q δ (H δ)
    (∀ δ > 0, δ ≤ 1/8 → ContinuousLaw (L δ) ∧ Regular (L δ) ∧
      Approximation q M Y Z b a (mixture q M Y Z b a (Trigger.law b M q.Q 0) w v) δ (H δ)) ∧
    TendstoUniformly (fun δ => Flat (L δ)) (Flat (Trigger.law b M q.Q 0)) (𝓝[>] 0) ∧
    TendstoUniformly W w (𝓝[>] 0) ∧ TendstoUniformly V v (𝓝[>] 0) ∧
    TendstoUniformly (fun δ => coupledPower b (L δ) (W δ) (V δ))
      (coupledPower b (Trigger.law b M q.Q 0) w v) (𝓝[>] 0)

theorem mixed_closed (hb : 0 ≤ b) (ha : 0 ≤ a) (h : MixedLimit q M Y Z b a w v) :
    Distributional q M Y Z b a (Trigger.law b M q.Q 0) w v := by
  obtain ⟨L,W,V,he,hl,hw,hv⟩ := h
  have hr := he.mono fun _ hm => full_reduction hb ha hm.1 hm.2
  refine (full_limit_iff q M Y Z hb ha).mpr
    ⟨closed_weak (Trigger.law_continuous _ _ _ _) hl hw
      (he.mono fun _ hi => ⟨hi.1,(full_reduction hb ha hi.1 hi.2).1⟩),?_⟩
  funext x
  exact tendsto_nhds_unique (point_limit hv x) (((point_limit hw x).const_sub 1).congr'
    (hr.mono fun _ hk => (congrFun hk.2 x).symm))

theorem recover_all (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hz : Distributional q M Y Z b a (Trigger.law b M q.Q 0) w v) :
    StrongRecovery q M Y Z b a w v := by
  obtain ⟨d,⟨hc,rfl,rfl⟩,_⟩ := (distributional_classification q M Y Z hb ha).mp hz
  obtain ⟨H,h⟩ := choose_delays hc
  refine ⟨H,fun δ hd hu => ⟨device_cont b M q.Q hd (h δ hd),device_regular b M q.Q hd hu (h δ hd),
    comparison hb ha hd hu hc (h δ hd) (fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl⟩)⟩,
    converge_law b M q.Q h,converge_state b M q.Q hc h,?_,converge_power b M q.Q hc h⟩
  apply vanishing half_limit
  intro δ hd _ x
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact history_error b M q.Q hd hc (h δ hd) x

theorem mixed_limit (h : StrongRecovery q M Y Z b a w v) : MixedLimit q M Y Z b a w v := by
  obtain ⟨H,g,hl,hw,hv,_⟩ := h
  refine ⟨_,_,_,?_,hl.tendstoLocallyUniformly,hw.tendstoLocallyUniformly,hv.tendstoLocallyUniformly⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with δ hd hu
  have k := g δ hd (le_of_lt hu)
  exact ⟨k.1,k.2.2.exact⟩

theorem coupled_closure (q : Shock.Strength) (M Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (w v : Scalar) :
    let S := Distributional q M Y Z b a (Trigger.law b M q.Q 0) w v
    (S ↔ StrongRecovery q M Y Z b a w v) ∧ (S ↔ MixedLimit q M Y Z b a w v) :=
  ⟨⟨recover_all hb ha,fun h => mixed_closed hb ha (mixed_limit h)⟩,
    ⟨fun h => mixed_limit (recover_all hb ha h),mixed_closed hb ha⟩⟩

end Kasumi.Selection

end

#print axioms Kasumi.Selection.profile_limit
#print axioms Kasumi.Selection.profile_device
#print axioms Kasumi.Selection.ambient_background
#print axioms Kasumi.Selection.ambient_pair
#print axioms Kasumi.Selection.induced_data
#print axioms Kasumi.Selection.induced_warm
#print axioms Kasumi.Selection.induced_feedback
#print axioms Kasumi.Selection.induced_heat
#print axioms Kasumi.Selection.induced_system
#print axioms Kasumi.Selection.full_reduction
#print axioms Kasumi.Selection.full_limit_iff
#print axioms Kasumi.Selection.distributional_classification
#print axioms Kasumi.Selection.unique_pair
#print axioms Kasumi.Selection.classical_approximation
#print axioms Kasumi.Selection.mechanical_event
#print axioms Kasumi.Selection.mechanical_solid
#print axioms Kasumi.Selection.joint_window
#print axioms Kasumi.Selection.invariants
#print axioms Kasumi.Selection.piecewise_weak
#print axioms Kasumi.Selection.projection
#print axioms Kasumi.Selection.site_congr
#print axioms Kasumi.Selection.site_estimate
#print axioms Kasumi.Selection.state_control
#print axioms Kasumi.Selection.comparison
#print axioms Kasumi.Selection.recover_distributional
#print axioms Kasumi.Selection.recover_closed
#print axioms Kasumi.Selection.mixed_closed
#print axioms Kasumi.Selection.recover_all
#print axioms Kasumi.Selection.mixed_limit
#print axioms Kasumi.Selection.coupled_closure
