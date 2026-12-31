import drive_solution

/-! WP 49. State estimates over compact forward windows and their spatial sections. -/
noncomputable section

namespace Kasumi.Drive
open General Coupled Set Metric MeasureTheory
open Validation.Moving Impact.Atlas
open scoped ENNReal

variable (M Y Z : ℝ) {a b x c r t : ℝ} {W : Set X}

/-- The projection of the observation window retains the time coordinate. -/
def footprint (W : Set X) := project 1 '' W

theorem compact_footprint (hW : IsCompact W) : IsCompact (footprint W) :=
  hW.image (project_smooth 1).continuous

def separator (hW : IsCompact W) : Cut ℝ :=
  ⟨fun z => Shock.plane (M-z),footprint W,(compact_footprint hW).measurableSet,fun y => |y 0|⟩

def chart (hW : IsCompact W) : Chart ℝ Bool := .split (separator M hW) (.leaf false) (.leaf true)

theorem stable_plane (hW : IsCompact W) (c r : ℝ) : Stable c r W (chart M hW) := by
  refine ⟨⟨fun _ _ => rfl,fun y hy => ⟨y,hy,rfl⟩,fun y _ => abs_nonneg _,?_⟩,
    trivial,trivial⟩
  intro z _ y _
  change |(M-z)*y 0 - (M-c)*y 0| ≤ |y 0| * dist z c
  rw [← sub_mul,sub_sub_sub_cancel_left,abs_mul,abs_sub_comm,Real.dist_eq,mul_comm]

theorem spatial (hW : IsCompact W) (c r : ℝ) :
    ((chart M hW).plan c r).spatial := by
  exact ⟨show (1 : Slot) ≠ 0 by decide,trivial,trivial⟩

theorem band_iff (hW : IsCompact W) (c r : ℝ) (p : X) :
    ((chart M hW).plan c r).uncertain p ↔ |p 1 - (M-c)*p 0| ≤ |p 0| * r := by
  simp only [chart,Chart.plan,Plan.uncertain,ite_self,or_false]
  rfl

theorem swept_volume (hW : IsCompact W) (c r : ℝ) :
    ((chart M hW).plan c r).cost = ∫⁻ y in footprint W, ENNReal.ofReal (|y 0| * r) := by
  simp only [chart,Chart.plan,Plan.cost,Plan.total,zero_add,add_zero]
  rfl

theorem swept_slice (hW : IsCompact W) (c r t : ℝ) :
    ((chart M hW).plan c r).total (sliceCost t) =
      ENNReal.ofReal (|t| * r) * volume (Validation.Moving.transverse t ⁻¹' footprint W) := by
  simp only [chart,Chart.plan,Plan.total,zero_add,add_zero,sliceCost,separator,Cut.guard,
    Validation.Moving.transverse,ins_self,setLIntegral_const]

theorem classify (hW : IsCompact W) (hx : 1 < x) (b a : ℝ) (p : X)
    (hp : level (Shock.plane (M-x)) p ≠ 0) (i : Bool) :
    p ∈ (field M Y Z b a x).geo.cell i ↔
      select ((chart M hW).pattern x) p = i := by
  change p 1 - (M-x)*p 0 ≠ 0 at hp
  simp only [chart,Chart.pattern,separator,select,Shock.level_eq]
  cases i
  · change (0 < (-1:ℝ)*(p 1-(M-(wave x).Q)*p 0)) ↔ _
    rw [wave_Q hx]
    rcases lt_or_gt_of_ne hp with o|o <;> split_ifs <;> simp <;> linarith
  · change (0 < (1:ℝ)*(p 1-(M-(wave x).Q)*p 0)) ↔ _
    rw [wave_Q hx]
    rcases lt_or_gt_of_ne hp with o|o <;> split_ifs <;> simp <;> linarith

theorem classified (hW : IsCompact W) (hx : 1 < x) (b a : ℝ) :
    Classified (volume.restrict W) id (field M Y Z b a x).geo.cell ((chart M hW).pattern x) := by
  filter_upwards [ae_restrict_of_ae (Impact.Atlas.full (Shock.plane (M-x)))] with p hp
  exact classify M Y Z hW hx b a p hp

theorem classified_slice (hW : IsCompact W) (hx : 1 < x) (b a t : ℝ) :
    Classified (volume.restrict (slice t ⁻¹' W)) (slice t) (field M Y Z b a x).geo.cell
      ((chart M hW).pattern x) := by
  filter_upwards [ae_restrict_of_ae (Onset.off_plane ((M-x)*t))] with p hp
  exact classify M Y Z hW hx b a _ (sub_ne_zero.mpr hp)

end Kasumi.Drive

namespace Kasumi.Drive
open General Coupled Set Metric MeasureTheory
open Validation.Moving
open scoped ENNReal

variable (M Y Z : ℝ) {a b x c r : ℝ} {W : Set X}

/-- The twelve entries are controlled even for another representative
of a solution. The two physical traces are compared separately. -/
theorem same_bulk {p q : Active.Mixed} (h : Onset.SameFuture p q) (i : Bool)
    (z : X) (hz : z ∈ closure (p.geo.cell i)) (ht : 0 ≤ z 0) :
    bulk p i z = bulk q i z := by
  obtain ⟨hu,hf⟩ := h.2.2.2.2.2 i z hz ht
  funext j
  obtain ⟨ht',hF,hp,hτ⟩ := hf j
  simp only [traceAt,Face.Trace.mk.injEq] at ht'
  obtain ⟨hρ,hv,he,hW,hs,hσ,hq⟩ := ht'
  simp only [bulk,hρ,hv,he,hp,hq,hW,hF,hτ,hσ,hs,hu,h.2.2.2.1,h.2.2.2.2.1]

theorem same_eulerian {p q : Active.Mixed} (h : Onset.SameFuture p q)
    {z : X} (ht : 0 ≤ z 0) : eulerian p z = eulerian q z := by
  unfold eulerian assemble
  rw [← h.1]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hz : z ∈ p.geo.cell i
  · rw [indicator_of_mem hz,indicator_of_mem hz]
    exact same_bulk h i z (subset_closure hz) ht
  simp [hz]

structure Controls (b a c r : ℝ) (W : Set X) (L J : ℝ) : Prop where
  gain : 0 ≤ L
  jump : 0 ≤ J
  smooth : ∀ p ∈ W, ∀ i, ∀ x ∈ closedBall c r,
    dist (bulk (field M Y Z b a x) i p) (bulk (field M Y Z b a c) i p) ≤ L * dist x c
  spread : ∀ p ∈ W, ∀ i j, dist (bulk (field M Y Z b a c) i p)
    (bulk (field M Y Z b a c) j p) ≤ J

theorem controls (hW : IsCompact W) (ht : ∀ p ∈ W, 0 ≤ p 0) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hl : 1 < c-r) (hr : 0 ≤ r) :
    ∃ L J, Controls M Y Z b a c r W L J := by
  obtain ⟨L,J,g,j,s,v⟩ := field_bounds M Y Z (u := c+r) hb ha hl hW ht
  have hc : c ∈ Icc (c-r) (c+r) := ⟨by linarith,by linarith⟩
  refine ⟨L,J,g,j,?_,fun p hp i k => v i k p hp c hc⟩
  intro p hp i x hx
  rw [Real.closedBall_eq_Icc] at hx
  rw [Real.dist_eq]
  exact s i p hp x hx c hc

variable {M Y Z} {L J : ℝ}

theorem in_domain (hl : 1 < c-r) (h : x ∈ closedBall c r) : 1 < x := by
  rw [Real.closedBall_eq_Icc] at h
  exact hl.trans_le h.1

theorem observe_controls {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Ω → X}
    (h : Controls M Y Z b a c r W L J) (hW : IsCompact W)
    (hι : ∀ᵐ y ∂μ, ι y ∈ W)
    (hc : ∀ x ∈ closedBall c r, Classified μ ι
      (field M Y Z b a x).geo.cell ((chart M hW).pattern x)) :
    FieldControl μ ι (chart M hW) (field M Y Z b a) c r L J := by
  refine ⟨h.gain,h.jump,hc,?_,?_⟩
  · intro x hx
    filter_upwards [hι] with y hy using fun i _ => h.smooth (ι y) hy i x hx
  filter_upwards [hι] with y hy using fun i j _ => h.spread (ι y) hy i j

theorem on_region (h : Controls M Y Z b a c r W L J) (hW : IsCompact W)
    (hl : 1 < c-r) :
    FieldControl (volume.restrict W) id (chart M hW) (field M Y Z b a) c r L J :=
  observe_controls h hW (ae_restrict_mem hW.measurableSet)
    fun _ hx => classified M Y Z hW (in_domain hl hx) b a

theorem on_section (h : Controls M Y Z b a c r W L J) (hW : IsCompact W)
    (hl : 1 < c-r) (t : ℝ) :
    FieldControl (volume.restrict (slice t ⁻¹' W)) (slice t) (chart M hW)
      (field M Y Z b a) c r L J :=
  observe_controls h hW (ae_restrict_mem ((slice_cont t).measurable hW.measurableSet))
    fun _ hx => classified_slice M Y Z hW (in_domain hl hx) b a t

end Kasumi.Drive

namespace Kasumi.Drive
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

variable (M Y Z : ℝ) {a b x : ℝ} {W : Set X}

theorem section_volume (hW : IsCompact W) (t : ℝ) :
    volume (slice t ⁻¹' W) ≠ ⊤ := by
  have h : slice t ⁻¹' W ⊆ Impact.Atlas.project 0 '' W :=
    fun z hz => ⟨slice t z,hz,Impact.Atlas.project_ins 0 t z⟩
  exact ne_top_of_le_ne_top (hW.image (Impact.Atlas.project_smooth 0).continuous).measure_lt_top.ne
    (measure_mono h)

set_option maxRecDepth 6144 in
theorem material_continuous (h : ∀ p ∈ W, 0 ≤ p 0) (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 1 < x)
    (i : Bool) : ContinuousOn (bulk (field M Y Z b a x) i) W := by
  intro p hp
  have k := (Regular.bulkC1 M Y Z i (p := (x,p)) hb ha hx (h p hp)).continuousAt
  have z : ContinuousAt (fun y : X => (x,y)) p :=
    continuousAt_const.prodMk_nhds continuousAt_id
  exact (k.comp z).continuousWithinAt

set_option maxRecDepth 6144 in
theorem region_measurable (hW : IsCompact W) (h : ∀ p ∈ W, 0 ≤ p 0)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 1 < x) :
    AEStronglyMeasurable (eulerian (field M Y Z b a x)) (volume.restrict W) := by
  refine state_measurable _ _ ?_ ?_
  · intro i
    exact (MovingGraph.cells_open (Shock.plane (M-(wave x).Q)) i).measurableSet
  intro i
  exact (material_continuous M Y Z h hb ha hx i).aestronglyMeasurable hW.measurableSet

set_option maxRecDepth 6144 in
theorem section_measurable (hW : IsCompact W) (h : ∀ p ∈ W, 0 ≤ p 0)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 1 < x) (t : ℝ) :
    AEStronglyMeasurable (eulerian (field M Y Z b a x) ∘ slice t)
      (volume.restrict (slice t ⁻¹' W)) := by
  let p := field M Y Z b a x
  have hi (i : Bool) : MeasurableSet (slice t ⁻¹' p.geo.cell i) :=
    (slice_cont t).measurable
      (MovingGraph.cells_open (Shock.plane (M-(wave x).Q)) i).measurableSet
  have hg (i : Bool) := ((material_continuous M Y Z h hb ha hx i).comp
    (slice_cont t).continuousOn (mapsTo_preimage (slice t) W)).aestronglyMeasurable
    (μ := volume) ((slice_cont t).measurable hW.measurableSet)
  have eq : eulerian p ∘ slice t =
      fun y => ∑ i, (slice t ⁻¹' p.geo.cell i).indicator (bulk p i ∘ slice t) y := by
    funext y
    simp only [Function.comp_apply,eulerian,assemble]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hy : slice t y ∈ p.geo.cell i <;> simp [hy]
  change AEStronglyMeasurable (eulerian p ∘ slice t) _
  rw [eq]
  exact Finset.aestronglyMeasurable_sum _ fun i _ => (hg i).indicator (hi i)

end Kasumi.Drive

namespace Kasumi.Drive
open Set Metric General Coupled MeasureTheory Validation.Moving
open scoped ENNReal

variable {M Y Z a b c r x L J : ℝ} {W : Set X}

def Outside (M c r : ℝ) (z : X) := |z 0| * r < |z 1 - (M-c)*z 0|

def costVolume (r : ℝ) (W : Set X) :=
  ∫⁻ y in footprint W, ENNReal.ofReal (|y 0| * r)

def costSlice (r : ℝ) (W : Set X) (t : ℝ) :=
  ENNReal.ofReal (|t| * r) * volume (transverse t ⁻¹' footprint W)

def Accuracy {Ω : Type*} [MeasurableSpace Ω] (ι : Ω → X) (μ : Measure Ω) (D : ℝ≥0∞)
    (M c r L J : ℝ) (p q : Active.Mixed) :=
  (∀ᵐ y ∂μ, Outside M c r (ι y) → dist (eulerian p (ι y)) (eulerian q (ι y)) ≤ L*r) ∧
  ∀ n : ℕ, 0 < n →
    let err := eulerian p ∘ ι - eulerian q ∘ ι
    MemLp err n μ ∧ eLpNorm err n μ ≤
      budget n (L*r) J (μ univ) (min (μ univ) D) ^ (1/(n:ℝ))

def FieldReport (M c r L J : ℝ) (W : Set X) (p q : Active.Mixed) :=
  Accuracy id (volume.restrict W) (costVolume r W) M c r L J p q ∧
    ∀ t, Accuracy (slice t) (volume.restrict (slice t ⁻¹' W)) (costSlice r W t) M c r L J p q

set_option maxRecDepth 6144 in
theorem off_band (h : Controls M Y Z b a c r W L J) (hW : IsCompact W)
    (hl : 1 < c-r) (hx : x ∈ closedBall c r) :
    ∀ᵐ p ∂volume.restrict W, Outside M c r p →
      dist (eulerian (field M Y Z b a x) p) (eulerian (field M Y Z b a c) p) ≤ L*r := by
  have g := (stable_plane M hW c r).field_bound hW.measurableSet (on_region h hW hl) hx 1
  filter_upwards [g.1] with p hp
  exact fun he => hp (fun hy => (not_le.mpr he) ((band_iff M hW c r p).mp hy))

set_option maxRecDepth 6144 in
theorem region_accuracy (h : Controls M Y Z b a c r W L J) (hW : IsCompact W)
    (ht : ∀ p ∈ W, 0 ≤ p 0) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hl : 1 < c-r) (hx : x ∈ closedBall c r) :
    Accuracy id (volume.restrict W) (costVolume r W) M c r L J
      (field M Y Z b a x) (field M Y Z b a c) := by
  refine ⟨off_band h hW hl hx,?_⟩
  intro n hn
  have g := (stable_plane M hW c r).lp hW.measurableSet hW.measure_lt_top.ne
    (on_region h hW hl) (fun z hz =>
      region_measurable M Y Z hW ht hb ha (in_domain hl hz)) hx hn
  rw [swept_volume] at g
  rw [Measure.restrict_apply_univ]
  exact g

set_option maxRecDepth 6144 in
theorem section_accuracy (h : Controls M Y Z b a c r W L J) (hW : IsCompact W)
    (ht : ∀ p ∈ W, 0 ≤ p 0) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hl : 1 < c-r) (hx : x ∈ closedBall c r) (t : ℝ) :
    Accuracy (slice t) (volume.restrict (slice t ⁻¹' W)) (costSlice r W t) M c r L J
      (field M Y Z b a x) (field M Y Z b a c) := by
  have g := (stable_plane M hW c r).instant hW.measurableSet (spatial M hW c r)
    t (on_section h hW hl t) hx
  constructor
  · filter_upwards [(g 1).1] with p hp
    exact fun he => hp (fun hy => (not_le.mpr he) ((band_iff M hW c r _).mp hy))
  intro n hn
  have hc := in_domain hl (mem_closedBall_self (x := c) (dist_nonneg.trans (mem_closedBall.mp hx)))
  have hm := (section_measurable M Y Z hW ht hb ha (in_domain hl hx) t).sub
    (section_measurable M Y Z hW ht hb ha hc t)
  have z := lp_from_moment hn (g n).2 (finite_budget _ _ _ (section_volume hW t) _) hm
  rw [swept_slice] at z
  rw [Measure.restrict_apply_univ]
  exact z

theorem field_report (h : Controls M Y Z b a c r W L J) (hW : IsCompact W)
    (ht : ∀ p ∈ W, 0 ≤ p 0) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hl : 1 < c-r) (hx : x ∈ closedBall c r) :
    FieldReport M c r L J W (field M Y Z b a x) (field M Y Z b a c) :=
  ⟨region_accuracy h hW ht hb ha hl hx,section_accuracy h hW ht hb ha hl hx⟩

end Kasumi.Drive

namespace Kasumi.Drive
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

variable {M Y Z a b k d x c r s L J : ℝ} {p q v : Active.Mixed} {W : Set X}

set_option maxRecDepth 6144 in
theorem accuracy_transfer {Ω : Type*} [MeasurableSpace Ω] {ι : Ω → X} {μ : Measure Ω}
    {D : ℝ≥0∞} (h : Accuracy ι μ D M c r L J p v)
    (he : Onset.SameFuture p q) (ht : ∀ᵐ y ∂μ, 0 ≤ ι y 0) :
    Accuracy ι μ D M c r L J q v := by
  constructor
  · filter_upwards [h.1,ht] with y hy hy'
    rw [← same_eulerian he hy']
    exact hy
  intro n hn
  have e : eulerian p ∘ ι - eulerian v ∘ ι =ᵐ[μ] eulerian q ∘ ι - eulerian v ∘ ι := by
    filter_upwards [ht] with y hy
    exact congrArg (· - eulerian v (ι y)) (same_eulerian he hy)
  exact ⟨⟨(h.2 n hn).1.1.congr e,(eLpNorm_congr_ae e).symm.trans_lt (h.2 n hn).1.2⟩,
    (eLpNorm_congr_ae e).symm.trans_le (h.2 n hn).2⟩

theorem report_transfer (h : FieldReport M c r L J W p v)
    (he : Onset.SameFuture p q) (hW : IsCompact W) (ht : ∀ y ∈ W, 0 ≤ y 0) :
    FieldReport M c r L J W q v := by
  refine ⟨accuracy_transfer h.1 he ?_,fun t => accuracy_transfer (h.2 t) he ?_⟩
  · filter_upwards [ae_restrict_mem hW.measurableSet] with y hy using ht y hy
  filter_upwards [ae_restrict_mem ((slice_cont t).measurable hW.measurableSet)] with y hy
  exact ht (slice t y) hy

theorem family_report (hb : 0 ≤ b) (ha : 0 ≤ a) (hW : IsCompact W)
    (ht : ∀ y ∈ W, 0 ≤ y 0) (hl : 1 < c-r) (h : Controls M Y Z b a c r W L J)
    (hp : Family M Y Z b a x p) (hx : x ∈ closedBall c r) :
    FieldReport M c r L J W p (field M Y Z b a c) :=
  report_transfer (field_report h hW ht hb ha hl hx)
    (complete_family M Y Z hb ha (canonical M Y Z hb ha hp.1) hp) hW ht

theorem all_readings (M Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hW : IsCompact W) (ht : ∀ y ∈ W, 0 ≤ y 0) (w : Window k d c r s) :
    ∃ L J, Controls M Y Z b a c r W L J ∧
      Observed M Y Z b a k d (recover k d) (field M Y Z b a (recover k d)) ∧
      ∀ z q, Observed M Y Z b a k d z q →
        z = recover k d ∧ |z-c| ≤ r ∧
        Onset.SameFuture (field M Y Z b a (recover k d)) q ∧
        FieldReport M c r L J W q (field M Y Z b a c) := by
  have hl : 1 < c-r := w.openEnd.trans_le (sub_le_sub_left w.nested c)
  obtain ⟨L,J,h⟩ := controls M Y Z hW ht hb ha hl w.radius
  obtain ⟨_,v,f⟩ := validated M Y Z hb ha hM w
  refine ⟨L,J,h,f,?_⟩
  intro z q hq
  have e := ((observed_iff M Y Z hb ha hM w.weight).mp hq).2.1
  subst z
  exact ⟨rfl,by rw [← Real.dist_eq]; exact v.inside,
    complete_family M Y Z hb ha f.1 hq.1,
    family_report hb ha hW ht hl h hq.1 v.inside⟩

theorem run_realized (M Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hW : IsCompact W) (ht : ∀ y ∈ W, 0 ≤ y 0)
    {k d ε : ℚ} (hk : 0 ≤ k) (hd : 1/2 < d) (he : 0 < ε) :
    let m : ℝ := runCenter k d ε
    let R : ℝ := runRadius k d ε
    1 < m - R ∧ 0 < R ∧ R ≤ ε ∧
    ∃ L J, Controls M Y Z b a m R W L J ∧
      Observed M Y Z b a k d (recover k d) (field M Y Z b a (recover k d)) ∧
      ∀ z q, Observed M Y Z b a k d z q →
        z = recover k d ∧ |z-m| ≤ R ∧
        Onset.SameFuture (field M Y Z b a (recover k d)) q ∧
        FieldReport M m R L J W q (field M Y Z b a m) := by
  intro m R
  have h := run_radius hk hd he
  have w := run_spec hk hd he
  exact ⟨w.openEnd,(Rat.cast_pos.mpr h.1),(Rat.cast_le.mpr h.2.1),
    all_readings M Y Z hb ha hM hW ht w⟩

end Kasumi.Drive

end

#print axioms Kasumi.Drive.compact_footprint
#print axioms Kasumi.Drive.stable_plane
#print axioms Kasumi.Drive.spatial
#print axioms Kasumi.Drive.band_iff
#print axioms Kasumi.Drive.swept_volume
#print axioms Kasumi.Drive.swept_slice
#print axioms Kasumi.Drive.classify
#print axioms Kasumi.Drive.classified
#print axioms Kasumi.Drive.classified_slice
#print axioms Kasumi.Drive.same_bulk
#print axioms Kasumi.Drive.same_eulerian
#print axioms Kasumi.Drive.controls
#print axioms Kasumi.Drive.in_domain
#print axioms Kasumi.Drive.observe_controls
#print axioms Kasumi.Drive.on_region
#print axioms Kasumi.Drive.on_section
#print axioms Kasumi.Drive.section_volume
#print axioms Kasumi.Drive.material_continuous
#print axioms Kasumi.Drive.region_measurable
#print axioms Kasumi.Drive.section_measurable
#print axioms Kasumi.Drive.off_band
#print axioms Kasumi.Drive.region_accuracy
#print axioms Kasumi.Drive.section_accuracy
#print axioms Kasumi.Drive.field_report
#print axioms Kasumi.Drive.accuracy_transfer
#print axioms Kasumi.Drive.report_transfer
#print axioms Kasumi.Drive.family_report
#print axioms Kasumi.Drive.all_readings
#print axioms Kasumi.Drive.run_realized
