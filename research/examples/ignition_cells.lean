import ignition_fit
import contact_values

/-! Thermal recovery across arbitrary finite measurable partitions. -/
noncomputable section

namespace Kasumi.Ignition.Piecewise
open General Coupled MeasureTheory Filter Set
open scoped Topology

/-! A finite closed cover allows any number of switches, including
accumulation in finite time. No list of crossing times is part of the data. -/
theorem pasting {C : Type*} [Fintype C] {A : C → Set ℝ}
    (closed : ∀ c, IsClosed (A c)) (cover : ∀ t, ∃ c, t ∈ A c)
    {u : ℝ → ℝ} {r t : ℝ}
    (h : ∀ c, t ∈ A c → HasDerivWithinAt u r (A c) t) : HasDerivAt u r t := by
  classical
  have e (s : Finset C) : HasDerivWithinAt u r (⋃ c ∈ s, A c) t := by
    induction s using Finset.induction_on with
    | empty =>
        apply HasFDerivWithinAt.of_not_mem_closure
        simp
    | @insert c s _ ih =>
        rw [Finset.set_biUnion_insert]
        refine HasDerivWithinAt.union ?_ ih
        by_cases ht : t ∈ A c
        · exact h c ht
        apply HasFDerivWithinAt.of_not_mem_closure
        rwa [(closed c).closure_eq]
  simpa only [Finset.mem_univ, iUnion_true, iUnion_eq_univ_iff.mpr cover,hasDerivWithinAt_univ]
    using e Finset.univ

variable {C E I : Type*} [MeasurableSpace E] {m : Geometry C E} {u : C → Scalar}
  {d : C} {x : X} {b U : ℝ}

open Metric TopologicalSpace

/-- The support of the physical restriction, independent of arbitrary
choices of the cell on sets of measure zero. -/
def region (m : Geometry C E) (c : C) :=
  {x : X | ∀ r : ℝ, 0 < r → 0 < volume (m.cell c ∩ ball x r)}

structure Partition (m : Geometry C E) : Prop where
  global : m.zone = univ
  cells : ∀ c, MeasurableSet (m.cell c)

theorem charged {c : C} (hx : x ∈ region m c) {s : Set X} (hs : s ∈ 𝓝 x) :
    0 < volume.restrict (m.cell c) s := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hs
  refine lt_of_lt_of_le ?_ (measure_mono hb)
  rw [Measure.restrict_apply measurableSet_ball, inter_comm]
  exact hx r hr

theorem region_closed (m : Geometry C E) (c : C) : IsClosed (region m c) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  change ¬ ∀ r : ℝ, 0 < r → 0 < volume (m.cell c ∩ ball x r) at hx
  push_neg at hx
  obtain ⟨r,hr,hb⟩ := hx
  refine mem_of_superset (ball_mem_nhds x hr) fun y hy h => ?_
  have a := charged (m := m) (c := c) (x := y) h (isOpen_ball.mem_nhds hy)
  rw [Measure.restrict_apply measurableSet_ball, inter_comm] at a
  exact (not_le.mpr a) hb

theorem typical (m : Geometry C E) (c : C) :
    ∀ᵐ y ∂volume.restrict (m.cell c), y ∈ region m c := by
  let μ := volume.restrict (m.cell c)
  have h : ∀ᵐ x ∂μ, ∀ s : countableBasis X, μ s.val = 0 → x ∉ s.val := by
    apply ae_all_iff.mpr
    intro s
    by_cases h₀ : μ s.val = 0
    · exact (show ∀ᵐ x ∂μ, x ∉ s.val from by rw [ae_iff];simpa using h₀).mono
        fun _ hx _ => hx
    exact Eventually.of_forall fun _ hz => (h₀ hz).elim
  filter_upwards [h] with x hx r hr
  obtain ⟨s,hs,hi,hb⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp (ball_mem_nhds x hr)
  have p : 0 < μ s := pos_iff_ne_zero.mpr (fun h₀ => hx ⟨s,hs⟩ h₀ hi)
  have q := p.trans_le (measure_mono hb)
  rwa [show μ = volume.restrict (m.cell c) from rfl,
    Measure.restrict_apply measurableSet_ball,inter_comm] at q

theorem upgrade {c : C} {f r : Scalar} (hf : Continuous f) (hr : Continuous r)
    (eq : ∀ᵐ y ∂volume.restrict (m.cell c), f y = r y) :
    EqOn f r (region m c) := by
  intro x hx
  by_contra hn
  have a := charged hx ((isOpen_ne_fun hf hr).mem_nhds hn)
  exact a.ne' (ae_iff.mp eq)

def Match (m : Geometry C E) (u : C → Scalar) :=
  ∀ c d x, x ∈ region m c → x ∈ region m d → u c x = u d x

def Full (m : Geometry C E) := ∀ x, ∃ c, x ∈ region m c

def joined (h : Full m) (u : C → Scalar) (x : X) := u (h x).choose x

theorem value (hm : Full m) (h : Match m u) (hx : x ∈ region m d) :
    joined hm u x = u d x :=
  h _ d x (hm x).choose_spec hx

variable [Fintype C]

theorem fill (k : Partition m) (a : ∀ᵐ x ∂volume.restrict m.zone, ∃! c, x ∈ m.cell c) :
    Full m := by
  rw [k.global,Measure.restrict_univ] at a
  have h : ∀ᵐ x ∂volume, ∀ c, x ∈ m.cell c → x ∈ region m c :=
    ae_all_iff.mpr fun c => (ae_restrict_iff' (k.cells c)).mp (typical m c)
  have he : (⋃ c,region m c) =ᵐ[volume] (univ : Set X) := by
    filter_upwards [h,a] with x hx hy
    obtain ⟨c,hc⟩ := hy.exists
    exact propext ⟨fun _ => trivial,fun _ => mem_iUnion.mpr ⟨c,hx c hc⟩⟩
  have hc : IsClosed (⋃ c, region m c) := isClosed_iUnion_of_finite fun c => region_closed m c
  exact iUnion_eq_univ_iff.mp (hc.ae_eq_univ_iff_eq.mp he)

theorem transport (hm : Full m) (h : Match m u) (hu : ∀ c, ContDiff ℝ 1 (u c))
    (x : X) (t : ℝ) {r : ℝ}
    (he : ∀ c, line b U x t ∈ region m c → Carrier.rate b U (u c) (line b U x t) = r) :
    HasDerivAt (fun s => joined hm u (line b U x s)) r t := by
  have hc : Continuous (line b U x) :=
    continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  let A := fun c => (line b U x) ⁻¹' (region m c)
  refine pasting (A := A) (fun c => (region_closed m c).preimage hc)
    (fun s => hm (line b U x s)) (fun c ht => ?_)
  rw [← he c ht]
  exact (along_line b U (hu c) x t).hasDerivWithinAt.congr_of_mem
    (fun _ hi => value hm h hi) ht

end Kasumi.Ignition.Piecewise

namespace Kasumi.Ignition.Piecewise
open General Coupled MeasureTheory Filter Set
open scoped Topology

variable {C E I : Type*} [MeasurableSpace E] {z g : Flow C E I} {b U Q δ : ℝ}
  {l h i : I} {c : C} {x : X}

def offset (b : ℝ) (z : Flow C E I) (i : I) (c : C) (x : X) :=
  (z.field c i).e x - base b x

def exchange (b U Q δ : ℝ) (z : Flow C E I) (l h : I) (c : C) (x : X) :=
  Trigger.law b U Q δ x ((z.field c l).e x) ((z.field c h).e x)

variable [Fintype C] [Fintype I]

/-- A solution with two unknown, piecewise-regular thermal fields.
Only their mechanical coefficients and conduction are copied. No
partition of the thermal budget, delay, or smooth continuation through
a front is assumed. Other constituents may also vary. -/
structure Free (g z : Flow C E I) (l h : I) (b U Q δ : ℝ) : Prop where
  solution : Solution z
  geometry : z.geo = g.geo
  mechanics : ∀ c i, i=l ∨ i=h →
    z.field c i = {(g.field c i) with e := (z.field c i).e}
  mode : ∀ y i, i=l ∨ i=h → z.mode y i = .through
  supplies : ∀ c, ∀ᵐ x ∂volume.restrict (g.geo.cell c),
    z.input c x l = g.input c x l + exchange b U Q δ z l h c x ∧
    z.input c x h = g.input c x h - exchange b U Q δ z l h c x
  initial : ∀ c x, x ∈ region g.geo c → x 0 = 0 →
    (z.field c l).e x = 1 ∧ (z.field c h).e x = 2

theorem energy_smooth (d : Carrier.Pair g l h b U) (f : Free g z l h b U Q δ)
    (c : C) (hi : i=l ∨ i=h) : ContDiff ℝ 1 (z.field c i).e := by
  have e : (z.field c i).e = z.current i Bulk.Field.thermal c 0 := by
    funext y
    have hr : (z.field c i).ρ y = 1 := by
      rw [f.mechanics c i hi]
      exact d.rho c i hi y
    simp only [Flow.current,Bulk.Field.thermal,Bulk.Field.mass,Fin.cases_zero,hr,one_mul,add_zero]
  rw [e]
  exact f.solution.regular.thermal i c 0

theorem offset_smooth (d : Carrier.Pair g l h b U) (f : Free g z l h b U Q δ)
    (hi : i=l ∨ i=h) (c : C) : ContDiff ℝ 1 (offset b z i c) :=
  (energy_smooth d f c hi).sub
    (contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Slot))))

theorem flux_cont (d : Carrier.Pair g l h b U) (f : Free g z l h b U Q δ) (c : C) :
    Continuous (exchange b U Q δ z l h c) := by
  let u : X → X × ℝ × ℝ := fun x => (x,(z.field c l).e x,(z.field c h).e x)
  have cf : Continuous u := continuous_id.prodMk
    ((energy_smooth d f c (.inl rfl)).continuous.prodMk
      (energy_smooth d f c (.inr rfl)).continuous)
  have t := (Trigger.law_continuous b U Q δ).comp cf
  simp only [Function.comp_def,u] at t
  unfold exchange
  exact t

theorem as_increment (d : Carrier.Pair g l h b U) (f : Free g z l h b U Q δ)
    (c : C) (hi : i=l ∨ i=h) :
    z.field c i = Carrier.addE (offset b z i c) (g.field c i) := by
  have eq : (fun x => (g.field c i).e x + offset b z i c x) = (z.field c i).e := by
    funext y
    unfold offset base
    rw [d.energy c i hi y,add_sub_cancel]
  unfold Carrier.addE
  rw [eq]
  exact f.mechanics c i hi

theorem from_energy (d : Carrier.Pair g l h b U) (f : Free g z l h b U Q δ)
    (hi : i=l ∨ i=h) (a : Interior g c x) (t : Interior z c x) :
    Carrier.rate b U (offset b z i c) x = z.input c x i - g.input c x i := by
  have hv : divergence (z.field c i).total x = z.input c x i := (t.laws i).energy
  have hu : divergence (g.field c i).total x = g.input c x i := (a.laws i).energy
  rw [as_increment d f c hi,Carrier.total_increment (f := g.field c i) (x := x)
    (a.laws i).regular (offset_smooth d f hi c) (a.laws i).mass,hu,
    Carrier.stream_eq d c hi,Carrier.stream_product] at hv
  exact eq_sub_of_add_eq' hv

theorem rates (d : Carrier.Pair g l h b U) (a : Solution g) (f : Free g z l h b U Q δ)
    (hx : x ∈ region g.geo c) :
    Carrier.rate b U (offset b z l c) x = exchange b U Q δ z l h c x ∧
    Carrier.rate b U (offset b z h c) x = -exchange b U Q δ z l h c x := by
  have t := f.solution.interior c
  rw [f.geometry] at t
  constructor
  · refine upgrade (Carrier.rate_cont b U (offset_smooth d f (.inl rfl) c)) (flux_cont d f c) ?_ hx
    filter_upwards [a.interior c,t,f.supplies c] with y ha ht hy
    rw [from_energy d f (.inl rfl) ha ht,hy.1,add_sub_cancel_left]
  refine upgrade (Carrier.rate_cont b U (offset_smooth d f (.inr rfl) c)) (flux_cont d f c).neg ?_ hx
  filter_upwards [a.interior c,t,f.supplies c] with y ha ht hy
  rw [from_energy d f (.inr rfl) ha ht,hy.2]
  simp

theorem transmits (f : Free g z l h b U Q δ) (hi : i=l ∨ i=h) :
    ∀ᵐ y ∂g.geo.surface,
      offset b z i (g.geo.plus y) (g.geo.point y) = offset b z i (g.geo.minus y) (g.geo.point y) := by
  rw [← f.geometry]
  filter_upwards [f.solution.transmission] with y hy
  have t := (hy i).transmission
  rw [show (z.face y i).mode = .through from f.mode y i hi] at t
  exact congrArg (fun v : Face.Trace => v.thermal - base b (z.geo.point y))
    (show (z.face y i).plus = (z.face y i).minus from t)

end Kasumi.Ignition.Piecewise

namespace Kasumi.Ignition.Piecewise
open General Coupled MeasureTheory Filter Set
open scoped Topology

variable {C E I : Type*} [MeasurableSpace E] {m : Geometry C E} [Fintype C]
  {u : C → Scalar} {g z : Flow C E I} {b U Q δ : ℝ}
  {l h i : I} {c : C} {x : X}

theorem continuous_joined (a : Full m) (h : Match m u) (hu : ∀ c, Continuous (u c)) :
    Continuous (joined a u) := by
  rw [continuous_iff_isClosed]
  intro s hs
  have e : (joined a u) ⁻¹' s = ⋃ c, region m c ∩ (u c ⁻¹' s) := by
    ext y
    simp only [mem_preimage,mem_iUnion,mem_inter_iff]
    exact ⟨fun hy => ⟨_,(a y).choose_spec,hy⟩,
      fun ⟨c,hc,hv⟩ => by rwa [value a h hc]⟩
  rw [e]
  exact isClosed_iUnion_of_finite fun c => (region_closed _ _).inter (hs.preimage (hu c))

def Consistent (m : Geometry C E) :=
  ∀ u : C → Scalar, (∀ c, Continuous (u c)) →
    (∀ᵐ y ∂m.surface, u (m.plus y) (m.point y) = u (m.minus y) (m.point y)) → Match m u

def part (hm : Full m) (b : ℝ) (z : Flow C E I) (i : I) := joined hm (offset b z i)

variable [Fintype I]

theorem across (t : Consistent g.geo) (d : Carrier.Pair g l h b U) (f : Free g z l h b U Q δ)
    (hi : i=l ∨ i=h) : Match g.geo (offset b z i) :=
  t _ (fun c => (offset_smooth d f hi c).continuous) (transmits f hi)

theorem read (t : Consistent g.geo) (d : Carrier.Pair g l h b U) (f : Free g z l h b U Q δ)
    (a : Full g.geo) (hi : i=l ∨ i=h) (hx : x ∈ region g.geo c) :
    (z.field c i).e x = base b x + part a b z i x := by
  unfold part
  rw [value a (across t d f hi) hx,offset,add_sub_cancel]

theorem part_cont (t : Consistent g.geo) (d : Carrier.Pair g l h b U) (f : Free g z l h b U Q δ)
    (a : Full g.geo) (hi : i=l ∨ i=h) : Continuous (part a b z i) :=
  continuous_joined a (across t d f hi) (fun c => (offset_smooth d f hi c).continuous)

def transfer (b U Q δ : ℝ) (u v : Scalar) (x : X) :=
  Trigger.law b U Q δ x (base b x + u x) (base b x + v x)

theorem pair_rate (t : Consistent g.geo) (d : Carrier.Pair g l h b U) (s : Solution g)
    (f : Free g z l h b U Q δ) (a : Full g.geo) (x : X) (r : ℝ) :
    let u := part a b z l
    let v := part a b z h
    let y := line b U x r
    let j := transfer b U Q δ u v y
    HasDerivAt (fun t => u (line b U x t)) j r ∧ HasDerivAt (fun t => v (line b U x t)) (-j) r := by
  dsimp only
  have e (c : C) (hc : line b U x r ∈ region g.geo c) :
      exchange b U Q δ z l h c (line b U x r) =
      transfer b U Q δ (part a b z l) (part a b z h) (line b U x r) := by
    unfold exchange transfer
    rw [read t d f a (.inl rfl) hc,read t d f a (.inr rfl) hc]
  exact ⟨transport a (across t d f (.inl rfl)) (offset_smooth d f (.inl rfl)) x r
      (fun c hc => ((rates d s f hc).1).trans (e c hc)),
    transport a (across t d f (.inr rfl)) (offset_smooth d f (.inr rfl)) x r
      (fun c hc => ((rates d s f hc).2).trans (congrArg Neg.neg (e c hc)))⟩

theorem initial_pair (t : Consistent g.geo) (d : Carrier.Pair g l h b U)
    (f : Free g z l h b U Q δ) (a : Full g.geo) (hx : x 0 = 0) :
    part a b z l x = 0 ∧ part a b z h x = 1 := by
  obtain ⟨c,hc⟩ := a x
  obtain ⟨e,r⟩ := f.initial c x hc hx
  rw [read t d f a (.inl rfl) hc,base,hx] at e
  rw [read t d f a (.inr rfl) hc,base,hx] at r
  constructor <;> linarith

theorem sum_law (t : Consistent g.geo) (d : Carrier.Pair g l h b U) (s : Solution g)
    (f : Free g z l h b U Q δ) (a : Full g.geo) (x : X) :
    part a b z h x = 1-part a b z l x := by
  let w (r : ℝ) := part a b z l (line b U x r) + part a b z h (line b U x r)
  have h₀ (r : ℝ) : HasDerivAt w 0 r := by
    obtain ⟨j,k⟩ := pair_rate t d s f a x r
    exact (j.add k).congr_deriv (add_neg_cancel _)
  have h₁ := is_const_of_deriv_eq_zero (fun r => (h₀ r).differentiableAt)
    (fun r => (h₀ r).deriv) (x 0) 0
  obtain ⟨a₀,a₁⟩ := initial_pair t d f a (clock b U x 0)
  unfold w at h₁
  rw [here,a₀,a₁] at h₁
  linarith only [h₁]

theorem flux (t : Consistent g.geo) (d : Carrier.Pair g l h b U) (s : Solution g)
    (f : Free g z l h b U Q δ) (a : Full g.geo) (hx : x ∈ region g.geo c) :
    exchange b U Q δ z l h c x = source b U Q δ (part a b z l) x := by
  unfold exchange source
  rw [read t d f a (.inl rfl) hx,read t d f a (.inr rfl) hx,sum_law t d s f a]

theorem trace_along (t : Consistent g.geo) (d : Carrier.Pair g l h b U) (s : Solution g)
    (f : Free g z l h b U Q δ) (a : Full g.geo) (x : X) :
    Branch δ (fun r => Trigger.amp b U Q (line b U x r))
      (fun r => Trigger.speed b U Q (line b U x r)) (fun r => part a b z l (line b U x r)) where
  zero := Trigger.amp_trace b U Q (.inl (clock _ _ _ _))
  start := (initial_pair t d f a (clock b U x 0)).1
  box _ _ := Trigger.amp_bounds _ _ _ _
  speed _ h₀ := Trigger.speed_nonneg _ _ _ (by rw [clock]; exact h₀)
  da _ _ := clock_rate _ _ _ _ _
  dy r _ := by
    have e := (pair_rate t d s f a x r).1
    unfold transfer at e
    rw [sum_law t d s f a] at e
    rw [← scalar]
    exact e

end Kasumi.Ignition.Piecewise

namespace Kasumi.Ignition.Piecewise
open General Coupled MeasureTheory Filter Set

variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I]
  {g z : Flow C E I} {l h : I} {b U Q δ : ℝ} {w : Scalar}

theorem trajectory (t : Consistent g.geo) (d : Carrier.Pair g l h b U)
    (s : Solution g) (f : Free g z l h b U Q δ) (a : Full g.geo) :
    Track b U Q δ (part a b z l) :=
  ⟨part_cont t d f a (.inl rfl), trace_along t d s f a⟩

theorem two_values (t : Consistent g.geo) (d : Carrier.Pair g l h b U)
    (s : Solution g) (f : Free g z l h b U Q δ) (a : Full g.geo) {c : C} {x : X}
    (hx : x ∈ region g.geo c) :
    (z.field c l).e x = base b x + part a b z l x ∧
    (z.field c h).e x = base b x + (1-part a b z l x) ∧
    exchange b U Q δ z l h c x = source b U Q δ (part a b z l) x :=
  ⟨read t d f a (.inl rfl) hx, by rw [read t d f a (.inr rfl) hx,sum_law t d s f a],
    flux t d s f a hx⟩

theorem pair_at (k : Partition g.geo) (t : Consistent g.geo) (d : Carrier.Pair g l h b U)
    (s : Solution g) (f : Free g z l h b U Q δ) (a : Full g.geo) :
    let u := part a b z l
    ∀ᵐ x ∂volume, ∀ c, x ∈ g.geo.cell c →
      (z.field c l).e x = base b x + u x ∧ (z.field c h).e x = base b x + (1-u x) ∧
      z.input c x l = g.input c x l + source b U Q δ u x ∧
      z.input c x h = g.input c x h - source b U Q δ u x := by
  dsimp only
  refine ae_all_iff.mpr fun c => (ae_restrict_iff' (k.cells c)).mp ?_
  filter_upwards [typical g.geo c, f.supplies c] with x hx hy
  obtain ⟨h₀,h₁,h₂⟩ := two_values t d s f a hx
  rw [h₂] at hy
  exact ⟨h₀,h₁,hy⟩

theorem determined_pair (t : Consistent g.geo) (d : Carrier.Pair g l h b U)
    (s : Solution g) (f : Free g z l h b U Q δ) (a : Full g.geo)
    (hd : 0 < δ) (hu : δ ≤ 1/4) {c : C} {x : X} (hx : x ∈ region g.geo c)
    (ht : 0 ≤ x 0) :
    (z.field c l).e x = base b x + Trigger.path b U Q δ x ∧
    (z.field c h).e x = base b x + (1-Trigger.path b U Q δ x) ∧
    exchange b U Q δ z l h c x = Trigger.power b U Q δ x := by
  have hv : part a b z l x = Trigger.path b U Q δ x := by
    simpa only [here,Trigger.path] using positive_branch (trace_along t d s f a x) hd hu ht
  obtain ⟨j,r,y⟩ := two_values t d s f a hx
  rw [hv] at j r
  exact ⟨j,r,by rw [y,← active_source b U Q hd.le hu]; unfold source;rw [hv]⟩

variable [DecidableEq I]

theorem actual (d : Carrier.Pair g l h b U) (f : Fitted g l h b U Q δ w) :
    Free g (trial g l h b U Q δ w) l h b U Q δ where
  solution := f.solution
  geometry := rfl
  mechanics _ _ _ := rfl
  mode := d.mode
  supplies c := Eventually.of_forall fun x =>
    ⟨(coupled d Q δ w c x).1,(coupled d Q δ w c x).2.1⟩
  initial c x _ ht := by
    unfold trial
    rw [(Carrier.cold d _ _ c x).1,(Carrier.hot d _ _ c x).1,f.initial x ht,ht]
    norm_num

omit [Fintype C] [Fintype I] in
theorem recovers (d : Carrier.Pair g l h b U) (a : Full g.geo)
    (Q δ : ℝ) (w : Scalar) :
    part a b (trial g l h b U Q δ w) l = w := by
  funext x
  unfold part joined offset trial base
  rw [(Carrier.cold d _ _ _ _).1,add_sub_cancel_left]

theorem possible (t : Consistent g.geo) (d : Carrier.Pair g l h b U)
    (s : Solution g) (a : Full g.geo) (Q : ℝ) {c : C} {x : X}
    (hx : x ∈ region g.geo c) (ht : 0 ≤ x 0) (m : ℝ) :
    (∃ z, Free g z l h b U Q 0 ∧ (z.field c l).e x = base b x + m) ↔
      m ∈ Icc 0 ((Trigger.amp b U Q x)^2) := by
  constructor
  · rintro ⟨z,f,e⟩
    rw [(two_values t d s f a hx).1,add_right_inj] at e
    rw [← e]
    simpa [Trigger.path,mem_Icc] using track_bound (trajectory t d s f a) le_rfl ht
  intro hm
  obtain ⟨w,hw,hv⟩ := (attainable b U Q x ht).mpr hm
  refine ⟨_,actual d (fit d s hw),?_⟩
  unfold trial base
  rw [(Carrier.cold d _ _ _ _).1,hv]

end Kasumi.Ignition.Piecewise

namespace Kasumi.Ignition.Piecewise
open General Coupled MeasureTheory Filter Set

variable {C E I : Type*} [MeasurableSpace E]
  {g z y : Flow C E I} {l h : I} {b U Q δ e p : ℝ} {u r v : Scalar}

theorem against_track (h : Covers b U Q u r e p) (w : Track b U Q 0 v) :
    ∀ᵐ x ∂volume.restrict (Trigger.tube b U Q),
      64*|v x-u x| ≤ e ∧ 32*|source b U Q 0 v x-r x| ≤ p := by
  have h₀ := h _ (stopped b U Q)
  have h₁ := h _ (active b U Q le_rfl (by norm_num))
  simp only [at_rest b U Q (δ := 0) le_rfl,Pi.zero_apply,mul_zero,
    active_source b U Q (δ := 0) le_rfl (by norm_num)] at h₀ h₁
  filter_upwards [h₀,h₁,ae_restrict_mem (Trigger.tube_closed b U Q).measurableSet] with x hx hy ht
  have a := track_bound w le_rfl ht.1.1
  have q := track_power w le_rfl (by norm_num) ht.1.1
  constructor
  · rw [← abs_of_pos (by norm_num : (0:ℝ) < 64),← abs_mul,abs_le]
    constructor <;> linarith only [a.1,a.2,hx.1,hy.1,
      le_abs_self (Trigger.path b U Q 0 x-u x),neg_le_abs (0-u x)]
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 32),← abs_mul,abs_le]
  constructor <;> linarith only [q.1,q.2,hx.2,hy.2,
    le_abs_self (Trigger.power b U Q 0 x-r x),neg_le_abs (0-r x)]

def Risk (g y z : Flow C E I) (l h : I) (b U Q e p : ℝ) :=
  ∀ᵐ x ∂volume.restrict (Trigger.tube b U Q), ∀ c, x ∈ g.geo.cell c →
    ∀ i, i=l ∨ i=h → 64 * |(y.field c i).e x - (z.field c i).e x| ≤ e ∧
      32 * |y.input c x i - z.input c x i| ≤ p

variable [Fintype C] [Fintype I]

theorem consistent (k : Partition g.geo) (s : Solution g) : Consistent g.geo := by
  have ha := s.cover
  rw [k.global,Measure.restrict_univ] at ha
  exact fun u hu he _ _ _ hc hd =>
    ContactValues.glue_support s.geometry k.global ha k.cells hu he hc hd

theorem risk_iff (k : Partition g.geo) (d : Carrier.Pair g l h b U) (s : Solution g)
    (fy : Free g y l h b U Q δ) (fz : Free g z l h b U Q δ)
    (a : Full g.geo) (e p : ℝ) :
    let u := part a b y l
    let v := part a b z l
    Risk g y z l h b U Q e p ↔ ∀ᵐ x ∂volume.restrict (Trigger.tube b U Q),
      64*|u x-v x| ≤ e ∧ 32*|source b U Q δ u x-source b U Q δ v x| ≤ p := by
  have t := consistent k s
  have hy := ae_restrict_of_ae (s := Trigger.tube b U Q) (pair_at k t d s fy a)
  have hz := ae_restrict_of_ae (s := Trigger.tube b U Q) (pair_at k t d s fz a)
  dsimp only
  constructor
  · intro hr
    have ha := s.cover
    rw [k.global,Measure.restrict_univ] at ha
    filter_upwards [hr,hy,hz,ae_restrict_of_ae (s := Trigger.tube b U Q) ha] with x h₁ h₂ h₃ h₄
    obtain ⟨c,hc⟩ := h₄.exists
    simpa only [(h₂ c hc).1,(h₃ c hc).1,(h₂ c hc).2.2.1,(h₃ c hc).2.2.1,
      add_sub_add_left_eq_sub] using h₁ c hc l (.inl rfl)
  intro hv
  filter_upwards [hv,hy,hz] with x h₁ h₂ h₃ c hc i hi
  rcases hi with rfl | rfl
  · rw [(h₂ c hc).1,(h₃ c hc).1,(h₂ c hc).2.2.1,(h₃ c hc).2.2.1,
      add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
    exact h₁
  rw [(h₂ c hc).2.1,(h₃ c hc).2.1,(h₂ c hc).2.2.2,(h₃ c hc).2.2.2,
    add_sub_add_left_eq_sub,sub_sub_sub_cancel_left,sub_sub_sub_cancel_left,
    abs_sub_comm,abs_sub_comm (source b U Q δ (part a b z l) x)]
  exact h₁

def FreeCenter (g : Flow C E I) (l h : I) (b U Q e p : ℝ) :=
  ∃ z, Free g z l h b U Q 0 ∧ ∀ y, Free g y l h b U Q 0 → Risk g y z l h b U Q e p

variable [DecidableEq I]

theorem free_equiv (k : Partition g.geo) (d : Carrier.Pair g l h b U) (s : Solution g)
    (Q e p : ℝ) : FreeCenter g l h b U Q e p ↔ CanFit b U Q e p := by
  have a := fill k s.cover
  have t := consistent k s
  constructor
  · rintro ⟨z,fz,hz⟩
    refine sufficient b U Q (required (trajectory t d s fz a) ?_)
    intro w hw
    have fy := actual d (fit d s hw)
    have h₁ := (risk_iff k d s fy fz a e p).mp (hz _ fy)
    rwa [recovers d] at h₁
  rintro ⟨v,hv,c⟩
  have fz := actual d (fit d s hv)
  refine ⟨_,fz,fun y fy => (risk_iff k d s fy fz a e p).mpr ?_⟩
  rw [recovers d]
  exact against_track c (trajectory t d s fy a)

theorem free_region (k : Partition g.geo) (d : Carrier.Pair g l h b U) (s : Solution g)
    (Q e p : ℝ) : FreeCenter g l h b U Q e p ↔ 1/2 ≤ e ∧ fastest ≤ p ∧ 1 ≤ e+p^2 :=
  (free_equiv k d s Q e p).trans (error_tradeoff _ _ _ _ _)

theorem free_joint (k : Partition g.geo) (d : Carrier.Pair g l h b U) (s : Solution g)
    (Q r : ℝ) : FreeCenter g l h b U Q r r ↔ joint ≤ r :=
  (free_equiv k d s Q r r).trans (joint_optimal _ _ _ _)

end Kasumi.Ignition.Piecewise

end

#print axioms Kasumi.Ignition.Piecewise.pasting
#print axioms Kasumi.Ignition.Piecewise.charged
#print axioms Kasumi.Ignition.Piecewise.region_closed
#print axioms Kasumi.Ignition.Piecewise.typical
#print axioms Kasumi.Ignition.Piecewise.upgrade
#print axioms Kasumi.Ignition.Piecewise.value
#print axioms Kasumi.Ignition.Piecewise.fill
#print axioms Kasumi.Ignition.Piecewise.transport
#print axioms Kasumi.Ignition.Piecewise.energy_smooth
#print axioms Kasumi.Ignition.Piecewise.offset_smooth
#print axioms Kasumi.Ignition.Piecewise.flux_cont
#print axioms Kasumi.Ignition.Piecewise.as_increment
#print axioms Kasumi.Ignition.Piecewise.from_energy
#print axioms Kasumi.Ignition.Piecewise.rates
#print axioms Kasumi.Ignition.Piecewise.transmits
#print axioms Kasumi.Ignition.Piecewise.continuous_joined
#print axioms Kasumi.Ignition.Piecewise.across
#print axioms Kasumi.Ignition.Piecewise.read
#print axioms Kasumi.Ignition.Piecewise.part_cont
#print axioms Kasumi.Ignition.Piecewise.pair_rate
#print axioms Kasumi.Ignition.Piecewise.initial_pair
#print axioms Kasumi.Ignition.Piecewise.sum_law
#print axioms Kasumi.Ignition.Piecewise.flux
#print axioms Kasumi.Ignition.Piecewise.trace_along
#print axioms Kasumi.Ignition.Piecewise.trajectory
#print axioms Kasumi.Ignition.Piecewise.two_values
#print axioms Kasumi.Ignition.Piecewise.pair_at
#print axioms Kasumi.Ignition.Piecewise.determined_pair
#print axioms Kasumi.Ignition.Piecewise.actual
#print axioms Kasumi.Ignition.Piecewise.recovers
#print axioms Kasumi.Ignition.Piecewise.possible
#print axioms Kasumi.Ignition.Piecewise.against_track
#print axioms Kasumi.Ignition.Piecewise.consistent
#print axioms Kasumi.Ignition.Piecewise.risk_iff
#print axioms Kasumi.Ignition.Piecewise.free_equiv
#print axioms Kasumi.Ignition.Piecewise.free_region
#print axioms Kasumi.Ignition.Piecewise.free_joint
