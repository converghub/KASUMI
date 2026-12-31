import GeneralConservative
import ImpactAtlasPatch

/-! A field estimate across moving discontinuities. Binary partitions can
use different transverse axes at successive cuts. The numerical path
determines where the estimates on the individual graphs are needed.
The possible disagreement set and the actual volume of the disagreement
are different quantities. Each result uses the measure explicitly supplied;
a fixed-time statement requires evidence on that very slice. -/
noncomputable section
namespace Kasumi.Validation.Moving
open General Coupled MeasureTheory Set
open Impact.Atlas hiding Test
open scoped ENNReal

section ScalarBound

variable {Ω Y C : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Y]
  {μ : Measure Ω} {u v : Ω → Y} {ε J : ℝ} {T : Set Ω} {B : ℝ≥0∞}

/-- The integral of the p-th power of the distance, without taking a root.
The extended nonnegative integral also handles general observation windows. -/
def moment (μ : Measure Ω) (p : ℕ) (u v : Ω → Y) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (dist (u x) (v x) ^ p) ∂μ

def budget (p : ℕ) (ε J : ℝ) (window mismatch : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (ε ^ p) * window +
    ENNReal.ofReal ((ε + J) ^ p - ε ^ p) * mismatch

/-- The jump surcharge replaces the smooth error on the misclassified set.
No measurability of that set is needed for this outer measure bound. -/
theorem moment_le (p : ℕ) (he : 0 ≤ ε) (hj : 0 ≤ J)
    (h : ∀ᵐ x ∂μ, dist (u x) (v x) ≤ ε + J ∧ (x ∉ T → dist (u x) (v x) ≤ ε))
    (hm : μ T ≤ B) :
    moment μ p u v ≤ budget p ε J (μ univ) B := by
  let a := ENNReal.ofReal (ε ^ p)
  let b := ENNReal.ofReal ((ε + J) ^ p - ε ^ p)
  let D := toMeasurable μ T
  have hd : MeasurableSet D := measurableSet_toMeasurable _ _
  have hsum : a + b = ENNReal.ofReal ((ε + J) ^ p) := by
    unfold a b
    rw [← ENNReal.ofReal_add (pow_nonneg he _)
      (sub_nonneg.mpr (pow_le_pow_left₀ he (le_add_of_nonneg_right hj) _)),
      add_sub_cancel]
  calc
    moment μ p u v ≤ ∫⁻ x, a + D.indicator (fun _ => b) x ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [h] with x hx
      by_cases hxD : x ∈ D
      · rw [indicator_of_mem hxD, hsum]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg hx.1 p)
      · rw [indicator_of_not_mem hxD, add_zero]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg
          (hx.2 fun hxT => hxD (subset_toMeasurable _ _ hxT)) p)
    _ = budget p ε J (μ univ) (μ T) := by
      rw [lintegral_add_left measurable_const, lintegral_const,
        lintegral_indicator hd, setLIntegral_const, show μ D = μ T from measure_toMeasurable _]
      rfl
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hm bot_le)

omit [MeasurableSpace Ω] in
/-- The continuation of the numerical fields must be accurate on their
matching true branches, also where the numerical classifier chose another
branch. The jump estimate compares only numerical fields. -/
theorem label_error {A B : Ω → C} {U V : C → Ω → Y} {x : Ω}
    (he : dist (U (A x) x) (V (A x) x) ≤ ε)
    (hj : dist (V (A x) x) (V (B x) x) ≤ J) :
    dist (U (A x) x) (V (B x) x) ≤ ε + J ∧
      (A x = B x → dist (U (A x) x) (V (B x) x) ≤ ε) := by
  exact ⟨(dist_triangle _ (V (A x) x) _).trans (add_le_add he hj),
    fun hab => by rw [← hab]; exact he⟩

theorem label_bound {a b : Ω → C} {U V : C → Ω → Y}
    (p : ℕ) (he : 0 ≤ ε) (hj : 0 ≤ J)
    (herr : ∀ᵐ x ∂μ, dist (U (a x) x) (V (a x) x) ≤ ε)
    (hjump : ∀ᵐ x ∂μ, ∀ c, dist (V c x) (V (b x) x) ≤ J)
    (hm : μ {x | a x ≠ b x} ≤ B) :
    moment μ p (fun x => U (a x) x) (fun x => V (b x) x) ≤
      budget p ε J (μ univ) B := by
  refine moment_le p he hj ?_ hm
  filter_upwards [herr, hjump] with x hx hy
  obtain ⟨h₁,h₂⟩ := label_error (A := a) (B := b) hx (hy _)
  exact ⟨h₁, fun h => h₂ (not_not.mp h)⟩

end ScalarBound


section Cells

variable {Ω C Y : Type*} [Fintype C] [NormedAddCommGroup Y]
  {A B : C → Set Ω} {U V : C → Ω → Y} {x : Ω} {c : C} {ε J : ℝ}

/-- The sum of the zero extensions. At a covered point there is one term. -/
def assemble (A : C → Set Ω) (U : C → Ω → Y) (x : Ω) :=
  ∑ c, (A c).indicator (U c) x

def switches (A B : C → Set Ω) : Set Ω :=
  {x | ∃ c, x ∈ A c ∧ x ∉ B c}

theorem assemble_eq (h : ∃! d, x ∈ A d) (hx : x ∈ A c) :
    assemble A U x = U c x := by
  unfold assemble
  rw [Finset.sum_eq_single c, indicator_of_mem hx]
  · intro d _ hd
    exact indicator_of_not_mem (fun hh => hd (h.unique hh hx)) _
  · simp

theorem assemble_error (hA : ∃! d, x ∈ A d) (hB : ∃! d, x ∈ B d)
    (he : ∀ d, x ∈ A d → dist (U d x) (V d x) ≤ ε)
    (hj : ∀ d c, x ∈ B c → dist (V d x) (V c x) ≤ J) :
    dist (assemble A U x) (assemble B V x) ≤ ε + J ∧
      (x ∉ switches A B → dist (assemble A U x) (assemble B V x) ≤ ε) := by
  obtain ⟨a,ha⟩ := hA.exists
  obtain ⟨b,hb⟩ := hB.exists
  rw [assemble_eq hA ha, assemble_eq hB hb]
  refine ⟨(dist_triangle _ (V a x) _).trans (add_le_add (he a ha) (hj a b hb)), ?_⟩
  intro hx
  have h : x ∈ B a := by
    by_contra hh
    exact hx ⟨a,ha,hh⟩
  rw [hB.unique hb h]
  exact he a ha

variable [MeasurableSpace Ω] {μ : Measure Ω} {T : Set Ω} {D : ℝ≥0∞}

/-- Null sets may be left uncovered or carry multiple labels. -/
theorem cells_bound (p : ℕ) (he : 0 ≤ ε) (hj : 0 ≤ J)
    (hA : ∀ᵐ x ∂μ, ∃! d, x ∈ A d) (hB : ∀ᵐ x ∂μ, ∃! d, x ∈ B d)
    (herr : ∀ᵐ x ∂μ, ∀ d, x ∈ A d → dist (U d x) (V d x) ≤ ε)
    (hjump : ∀ᵐ x ∂μ, ∀ d c, x ∈ B c → dist (V d x) (V c x) ≤ J)
    (hmiss : ∀ᵐ x ∂μ, x ∈ switches A B → x ∈ T) (ht : μ T ≤ D) :
    moment μ p (assemble A U) (assemble B V) ≤ budget p ε J (μ univ) D := by
  refine moment_le p he hj ?_ ht
  filter_upwards [hA, hB, herr, hjump, hmiss] with x ha hb hx hy hm
  obtain ⟨ha₁,ha₂⟩ := assemble_error ha hb hx hy
  exact ⟨ha₁, fun h => ha₂ (mt hm h)⟩

end Cells


section Graph

open scoped symmDiff

/-- All coordinates other than n range over S. The n-th coordinate is free. -/
def column (n : Slot) (S : Set Vec) : Set X := project n ⁻¹' S

def lower (g : Graph) : Set X := {x | level g x ≤ 0}

def changed (g h : Graph) : Set X := lower g ∆ lower h

theorem lower_meas (g : Graph) : MeasurableSet (lower g) :=
  measurableSet_le (level_smooth g).continuous.measurable measurable_const

theorem fibre_iff {g h : Graph} (ha : g.n = h.n) (t : ℝ) (y : Vec) :
    ins h.n t y ∈ changed g h ↔
      t ∈ Ioc (min (g.height y) (h.height y)) (max (g.height y) (h.height y)) := by
  have e : level g (ins h.n t y) = t - g.height y := by
    rw [← ha, level_ins]
  simp only [changed, mem_symmDiff, lower, mem_setOf_eq, e, level_ins, sub_nonpos,
    not_le, mem_Ioc, min_lt_iff, le_max_iff]
  constructor
  · rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩)
    · exact ⟨Or.inr h₂, Or.inl h₁⟩
    · exact ⟨Or.inl h₂, Or.inr h₁⟩
  · rintro ⟨(h₁|h₁), (h₂|h₂)⟩
    · exact (not_lt.mpr h₂ h₁).elim
    · exact Or.inr ⟨h₂,h₁⟩
    · exact Or.inl ⟨h₂,h₁⟩
    · exact (not_lt.mpr h₂ h₁).elim

/-- The actual volume with a different binary decision has no factor two.
The height difference is signed before taking its absolute value per fibre. -/
theorem change_volume {g h : Graph} {S : Set Vec} (ha : g.n = h.n)
    (hs : MeasurableSet S) :
    volume (changed g h ∩ column h.n S) =
      ∫⁻ y in S, ENNReal.ofReal |g.height y - h.height y| := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Slot => ℝ) h.n).symm
  have ep : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Slot => ℝ) h.n).symm _
  have hc : MeasurableSet (changed g h ∩ column h.n S) :=
    ((lower_meas g).symmDiff (lower_meas h)).inter
      (hs.preimage (project_smooth h.n).continuous.measurable)
  rw [← ep.measure_preimage_emb e.measurableEmbedding (changed g h ∩ column h.n S)]
  change volume.prod volume (e ⁻¹' (changed g h ∩ column h.n S)) = _
  rw [Measure.prod_apply_symm (e.measurable hc), ← lintegral_indicator hs]
  apply lintegral_congr
  intro y
  change volume {t | ins h.n t y ∈ changed g h ∩ column h.n S} = _
  by_cases hy : y ∈ S
  · have ht : {t | ins h.n t y ∈ changed g h ∩ column h.n S} =
        Ioc (min (g.height y) (h.height y)) (max (g.height y) (h.height y)) := by
      ext t
      simp only [mem_setOf_eq, mem_inter_iff, column, mem_preimage, project_ins, hy,
        and_true, fibre_iff ha]
    rw [ht, Real.volume_Ioc, max_sub_min_eq_abs, abs_sub_comm, indicator_of_mem hy]
  · have ht : {t | ins h.n t y ∈ changed g h ∩ column h.n S} = ∅ := by
      ext t
      simp [column, project_ins, hy]
    rw [ht, measure_empty, indicator_of_not_mem hy]


/-- The computed graph has a transverse footprint and an error width.
The width may vary over that footprint. -/
structure Guard where
  base : Set Vec
  measured : MeasurableSet base
  width : Vec → ℝ

def Guard.cost (s : Guard) := ∫⁻ y in s.base, ENNReal.ofReal (s.width y)

structure Tracks (W : Set X) (g h : Graph) (s : Guard) : Prop where
  axis : g.n = h.n
  cover : W ⊆ column h.n s.base
  error : ∀ y ∈ s.base, |g.height y - h.height y| ≤ s.width y

def tube (h : Graph) (s : Guard) : Set X :=
  {x | |level h x| ≤ s.width (project h.n x)}

variable {g h : Graph} {s : Guard} {W : Set X} {x : X}

theorem agree_off (hx : x ∉ changed g h) : level g x ≤ 0 ↔ level h x ≤ 0 := by
  constructor
  · intro a
    by_contra b
    exact hx (mem_symmDiff.mpr (.inl ⟨a,b⟩))
  · intro a
    by_contra b
    exact hx (mem_symmDiff.mpr (.inr ⟨a,b⟩))

namespace Tracks

theorem locate (t : Tracks W g h s) (hw : x ∈ W) (hx : x ∈ changed g h) :
    x ∈ tube h s := by
  have hb := abs_sub_le_iff.mp (t.error _ (t.cover hw))
  change |level h x| ≤ s.width (project h.n x)
  apply abs_le.mpr
  rw [level]
  rcases mem_symmDiff.mp hx with ⟨ha,hc⟩|⟨ha,hc⟩
  · change level g x ≤ 0 at ha
    change ¬ level h x ≤ 0 at hc
    rw [level, t.axis] at ha
    rw [level] at hc
    constructor <;> linarith [hb.1, hb.2]
  · change level h x ≤ 0 at ha
    change ¬ level g x ≤ 0 at hc
    rw [level] at ha
    rw [level, t.axis] at hc
    constructor <;> linarith [hb.1, hb.2]

theorem volume_le (t : Tracks W g h s) :
    volume (changed g h ∩ W) ≤ s.cost := by
  refine le_trans (b := volume (changed g h ∩ column h.n s.base))
    (measure_mono (inter_subset_inter_right (changed g h) t.cover)) ?_
  rw [change_volume t.axis s.measured]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem s.measured] with y hy
  exact ENNReal.ofReal_le_ofReal (t.error y hy)

end Tracks

/-- A transverse cube is measured in the maximum norm. -/
def cubeGuard (z : Vec) (r δ : ℝ) : Guard :=
  ⟨Metric.closedBall z r, Metric.isClosed_closedBall.measurableSet, fun _ => δ⟩

theorem cube_cost (z : Vec) {r : ℝ} (hr : 0 ≤ r) (δ : ℝ) :
    (cubeGuard z r δ).cost = ENNReal.ofReal δ * ENNReal.ofReal ((2*r)^3) := by
  simp only [Guard.cost, cubeGuard, setLIntegral_const, Real.volume_pi_closedBall z hr,
    Axis, Fintype.card_fin]

/-- A bound from approximate heights at finitely many transverse markers
and variation estimates between markers. -/
theorem from_markers (ha : g.n = h.n) (hw : W ⊆ column h.n s.base)
    (P : Finset Vec) (ρ δ L : ℝ) (hl : 0 ≤ L)
    (cover : ∀ y ∈ s.base, ∃ z ∈ P, dist y z ≤ ρ)
    (checks : ∀ z ∈ P, |g.height z - h.height z| ≤ δ)
    (variation : ∀ y ∈ s.base, ∀ z ∈ P, |(g.height y - h.height y) -
      (g.height z - h.height z)| ≤ L * dist y z)
    (budgeted : ∀ y ∈ s.base, δ + L * ρ ≤ s.width y) :
    Tracks W g h s := by
  refine ⟨ha,hw,?_⟩
  intro y hy
  obtain ⟨z,hz,hρ⟩ := cover y hy
  have he := (variation y hy z hz).trans (mul_le_mul_of_nonneg_left hρ hl)
  exact (abs_le.mpr (by
    have hb := abs_sub_le_iff.mp he
    have hc := abs_le.mp (checks z hz)
    constructor <;> linarith [hb.1, hb.2, hc.1, hc.2])).trans (budgeted y hy)

end Graph


section Time

abbrev Plane := Fin 2 → ℝ

def slice (t : ℝ) (x : Vec) : X := ins 0 t x
def transverse (t : ℝ) (z : Plane) : Vec := ins 0 t z

theorem slice_cont (t : ℝ) : Continuous (slice t) :=
  Continuous.finInsertNth (π := fun _ => ℝ) 0 continuous_const continuous_id

theorem transverse_cont (t : ℝ) : Continuous (transverse t) :=
  Continuous.finInsertNth (π := fun _ => ℝ) 0 continuous_const continuous_id

theorem slice_swap (i : Axis) (t y : ℝ) (z : Plane) :
    slice t (ins i y z) = ins i.succ y (transverse t z) := by
  funext k
  fin_cases i <;> fin_cases k <;> rfl

theorem slice_change {g h : Graph} {S : Set Vec} (ha : g.n = h.n)
    (hs : MeasurableSet S) (hn : h.n ≠ 0) (t : ℝ) :
    volume (slice t ⁻¹' (changed g h ∩ column h.n S)) =
      ∫⁻ z in transverse t ⁻¹' S, ENNReal.ofReal
        |g.height (transverse t z) - h.height (transverse t z)| := by
  obtain ⟨i,hi⟩ := Fin.exists_succ_eq.mpr hn
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Axis => ℝ) i).symm
  have ep : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Axis => ℝ) i).symm _
  have hc : MeasurableSet (changed g h ∩ column h.n S) :=
    ((lower_meas g).symmDiff (lower_meas h)).inter
      (hs.preimage (project_smooth h.n).continuous.measurable)
  rw [← ep.measure_preimage_emb e.measurableEmbedding (slice t ⁻¹' _)]
  change volume.prod volume (e ⁻¹' (slice t ⁻¹' (changed g h ∩ column h.n S))) = _
  rw [Measure.prod_apply_symm (e.measurable (hc.preimage (slice_cont t).measurable)),
    ← lintegral_indicator (hs.preimage (transverse_cont t).measurable)]
  apply lintegral_congr
  intro z
  change volume {y | slice t (ins i y z) ∈ changed g h ∩ column h.n S} = _
  simp_rw [slice_swap, hi]
  by_cases hz : transverse t z ∈ S
  · have hu : {y | ins h.n y (transverse t z) ∈ changed g h ∩ column h.n S} =
        Ioc (min (g.height (transverse t z)) (h.height (transverse t z)))
          (max (g.height (transverse t z)) (h.height (transverse t z))) := by
      ext y
      simp only [mem_setOf_eq, mem_inter_iff, column, mem_preimage, project_ins, hz,
        and_true, fibre_iff ha]
    rw [hu,Real.volume_Ioc,max_sub_min_eq_abs,abs_sub_comm,
      indicator_of_mem (show z ∈ transverse t ⁻¹' S from hz)]
  · have hu : {y | ins h.n y (transverse t z) ∈ changed g h ∩ column h.n S} = ∅ := by
      ext y
      simp [column,project_ins,hz]
    rw [hu,measure_empty,indicator_of_not_mem (show z ∉ transverse t ⁻¹' S from hz)]

def sliceCost (t : ℝ) (s : Guard) :=
  ∫⁻ z in transverse t ⁻¹' s.base, ENNReal.ofReal (s.width (transverse t z))

namespace Tracks

theorem at_time {W : Set X} {g h : Graph} {s : Guard} (a : Tracks W g h s)
    (hn : h.n ≠ 0) (t : ℝ) :
    volume (slice t ⁻¹' (changed g h ∩ W)) ≤ sliceCost t s := by
  refine le_trans (b := volume (slice t ⁻¹' (changed g h ∩ column h.n s.base)))
    (measure_mono (preimage_mono (inter_subset_inter_right (changed g h) a.cover))) ?_
  rw [slice_change a.axis s.measured hn]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (s.measured.preimage (transverse_cont t).measurable)] with z hz
  exact ENNReal.ofReal_le_ofReal (a.error _ hz)

end Tracks

end Time


section Trees

variable {C : Type}

/-- Numerical decision tree. A cut only needs a guard above points
which arrive there according to the numerical decisions. -/
inductive Plan (C : Type)
| leaf (c : C)
| split (h : Graph) (s : Guard) (l r : Plan C)

def Plan.tree : Plan C → Patch C
  | .leaf c => .leaf c
  | .split h _ l r => .split h l.tree r.tree

def Plan.total (κ : Guard → ℝ≥0∞) : Plan C → ℝ≥0∞
  | .leaf _ => 0
  | .split _ s l r => κ s + (l.total κ + r.total κ)

def Plan.cost (q : Plan C) := q.total Guard.cost

def Plan.cuts (P : Graph → Prop) : Plan C → Prop
  | .leaf _ => True
  | .split h _ l r => P h ∧ l.cuts P ∧ r.cuts P

def Plan.spatial (q : Plan C) := q.cuts (fun h => h.n ≠ 0)

def Plan.uncertain : Plan C → X → Prop
  | .leaf _, _ => False
  | .split h s l r, x =>
    x ∈ tube h s ∨ if level h x ≤ 0 then l.uncertain x else r.uncertain x

/-- The two trees allow repeated labels, changing graph axes from one
node to another and coincident or crossing graphs. -/
inductive Aligned : Set X → Patch C → Plan C → Prop
  | leaf (W : Set X) (c : C) : Aligned W (.leaf c) (.leaf c)
  | split {W : Set X} {g h : Graph} {s : Guard} {l r : Patch C} {u v : Plan C}
      (top : Tracks W g h s)
      (left : Aligned (W ∩ lower h) l u)
      (right : Aligned (W ∩ (lower h)ᶜ) r v) :
      Aligned W (.split g l r) (.split h s u v)

def displaced (W : Set X) (p : Patch C) (q : Plan C) :=
  {x | select p x ≠ select q.tree x} ∩ W

variable {W : Set X} {p : Patch C} {q : Plan C} {x : X}

theorem first_change {g h : Graph} {s : Guard} {l r : Patch C} {u v : Plan C}
    (hx : x ∈ displaced W (.split g l r) (.split h s u v)) :
    x ∈ changed g h ∩ W ∨
      x ∈ displaced (W ∩ lower h) l u ∨ x ∈ displaced (W ∩ (lower h)ᶜ) r v := by
  obtain ⟨hn,hw⟩ := hx
  by_cases hc : x ∈ changed g h
  · exact .inl ⟨hc,hw⟩
  have he := agree_off hc
  change select (.split g l r) x ≠ select (.split h u.tree v.tree) x at hn
  rw [select,select] at hn
  by_cases hh : level h x ≤ 0
  · rw [if_pos (he.mpr hh), if_pos hh] at hn
    exact .inr (.inl ⟨hn,hw,hh⟩)
  · rw [if_neg (mt he.mp hh), if_neg hh] at hn
    exact .inr (.inr ⟨hn,hw,hh⟩)

namespace Aligned

theorem locate (a : Aligned W p q) (hx : x ∈ displaced W p q) :
    q.uncertain x := by
  induction a with
  | leaf W c => exact (hx.1 rfl).elim
  | @split W g h s l r u v ht _ _ il ir =>
    rw [Plan.uncertain]
    rcases first_change hx with h₁ | h₂ | h₃
    · exact .inl (ht.locate hx.2 h₁.1)
    · have hl : level h x ≤ 0 := h₂.2.2
      exact .inr (by rw [if_pos hl]; exact il h₂)
    · have hr : ¬ level h x ≤ 0 := h₃.2.2
      exact .inr (by rw [if_neg hr]; exact ir h₃)

theorem label (a : Aligned W p q) (hw : x ∈ W) (hx : ¬ q.uncertain x) :
    select p x = select q.tree x := by
  by_contra hn
  exact hx (a.locate ⟨hn,hw⟩)

/-- Pullback permits an independent measure on a fixed-time slice. -/
theorem pull_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Ω → X} {P : Graph → Prop} {κ : Guard → ℝ≥0∞} (a : Aligned W p q)
    (hc : q.cuts P)
    (price : ∀ {W g h s}, Tracks W g h s → P h → μ (ι ⁻¹' (changed g h ∩ W)) ≤ κ s) :
    μ (ι ⁻¹' displaced W p q) ≤ q.total κ := by
  induction a with
  | leaf W c => simp [displaced, select, Plan.tree, Plan.total]
  | @split W g h s l r u v ht _ _ il ir =>
    let L := ι ⁻¹' displaced (W ∩ lower h) l u
    let R := ι ⁻¹' displaced (W ∩ (lower h)ᶜ) r v
    rw [Plan.total]
    rw [Plan.cuts] at hc
    calc
      _ ≤ μ ((ι ⁻¹' (changed g h ∩ W)) ∪ (L ∪ R)) :=
        measure_mono (fun x hx => first_change (x := ι x) hx)
      _ ≤ _ := (measure_union_le _ _).trans
        (add_le_add (price ht hc.1) ((measure_union_le L R).trans
          (add_le_add (il hc.2.1) (ir hc.2.2))))

theorem measure_le (a : Aligned W p q) :
    volume (displaced W p q) ≤ q.cost := by
  have hh (v : Plan C) : v.cuts (fun _ => True) := by
    induction v with
    | leaf c => exact trivial
    | split _ _ _ _ hl hr => exact ⟨trivial,hl,hr⟩
  exact a.pull_bound (μ := volume) (ι := id) (κ := Guard.cost) (hh q)
    (fun h _ => h.volume_le)

theorem slice_le (a : Aligned W p q) (hs : q.spatial) (t : ℝ) :
    volume (slice t ⁻¹' displaced W p q) ≤ q.total (sliceCost t) :=
  a.pull_bound (P := fun h => h.n ≠ 0) hs (fun h hn => h.at_time hn t)

theorem switch_bound (a : Aligned W p q) (hw : MeasurableSet W) :
    (volume.restrict W) {x | select p x ≠ select q.tree x} ≤ min (volume W) q.cost := by
  rw [Measure.restrict_apply' hw]
  exact le_min (measure_mono inter_subset_right) a.measure_le

end Aligned

end Trees


section Fields

variable {C : Type} {E F I : Type*} [MeasurableSpace E] [MeasurableSpace F]
  {Y : Type*} [NormedAddCommGroup Y] {ε J : ℝ}
  {W : Set X} {p : Patch C} {q : Plan C}

/-- Compare the actual cell membership, up to a null set, with a tree.
The observation window is common. The interface spaces can be different. -/
def Classified {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ι : Ω → X)
    (A : C → Set X) (p : Patch C) :=
  ∀ᵐ y ∂μ, ∀ c, ι y ∈ A c ↔ select p (ι y) = c

def Represents (W : Set X) (A : C → Set X) (p : Patch C) :=
  Classified (volume.restrict W) id A p

variable {A B : C → Set X} {U V : C → X → Y}

theorem covered {x : X} (h : ∀ c, x ∈ A c ↔ select p x = c) :
    ∃! c, x ∈ A c :=
  ⟨select p x, (h _).mpr rfl, fun _ hc => ((h _).mp hc).symm⟩

namespace Represents

theorem cover (h : Represents W A p) :
    ∀ᵐ x ∂volume.restrict W, ∃! c, x ∈ A c := by
  filter_upwards [h] with x hx using covered (p := p) hx

end Represents

/-- A state in the bulk includes the constitutive energy at the attained
deformation and all pair reactions. The metric is the maximum over the
entries and constituents. Coordinates are assumed scaled before use. -/
abbrev Values (I : Type*) := I →
  ℝ × Vec × ℝ × ℝ × Vec × Mat × ℝ × Mat × Mat × ℝ × ℝ × (I → Vec)

def bulk (f : Flow C E I) (c : C) (x : X) : Values I :=
  fun i =>
    let b := f.field c i
    (b.ρ x, b.v x, b.e x, b.pressure x, b.q x, b.F x, b.W (b.F x),
      b.τ x, b.stress x, f.input c x i, f.entropy c i x, f.transfer c x i)

variable [Fintype C]

namespace Aligned

/-- Observe a window in space-time or along a measurement map.
The assumptions, including the exceptional sets, use this observation measure. -/
theorem observe {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Ω → X} {D : ℝ≥0∞} (a : Aligned W p q)
    (hw : ∀ᵐ y ∂μ, ι y ∈ W) (hm : μ (ι ⁻¹' displaced W p q) ≤ D)
    (hA : Classified μ ι A p) (hB : Classified μ ι B q.tree)
    (n : ℕ) (he : 0 ≤ ε) (hj : 0 ≤ J)
    (herr : ∀ᵐ y ∂μ, ∀ d, ι y ∈ A d → dist (U d (ι y)) (V d (ι y)) ≤ ε)
    (hjump : ∀ᵐ y ∂μ, ∀ d c, ι y ∈ B c → dist (V d (ι y)) (V c (ι y)) ≤ J) :
    (∀ᵐ y ∂μ, ¬ q.uncertain (ι y) →
      dist (assemble A U (ι y)) (assemble B V (ι y)) ≤ ε) ∧
    moment μ n (assemble A U ∘ ι) (assemble B V ∘ ι) ≤
      budget n ε J (μ univ) (min (μ univ) D) := by
  have h : ∀ᵐ y ∂μ, dist (assemble A U (ι y)) (assemble B V (ι y)) ≤ ε + J ∧
      (ι y ∉ displaced W p q → dist (assemble A U (ι y)) (assemble B V (ι y)) ≤ ε) := by
    filter_upwards [hw, hA, hB, herr, hjump] with y hy ha hb hx hz
    have H := assemble_error (covered ha) (covered hb) hx hz
    refine ⟨H.1, fun hn => H.2 ?_⟩
    rintro ⟨c,hc,hd⟩
    apply hn
    refine ⟨fun heq => hd ((hb _).mpr ?_),hy⟩
    exact heq.symm.trans ((ha _).mp hc)
  constructor
  · filter_upwards [h] with y hy
    exact fun hn => hy.2 (mt a.locate hn)
  · exact moment_le n he hj h (le_min (measure_mono (subset_univ _)) hm)

theorem assemble_bound (a : Aligned W p q) (hw : MeasurableSet W)
    (hA : Represents W A p) (hB : Represents W B q.tree)
    (n : ℕ) (he : 0 ≤ ε) (hj : 0 ≤ J)
    (herr : ∀ᵐ x ∂volume.restrict W, ∀ d, x ∈ A d → dist (U d x) (V d x) ≤ ε)
    (hjump : ∀ᵐ x ∂volume.restrict W, ∀ d c, x ∈ B c → dist (V d x) (V c x) ≤ J) :
    (∀ᵐ x ∂volume.restrict W, ¬ q.uncertain x →
      dist (assemble A U x) (assemble B V x) ≤ ε) ∧
    moment (volume.restrict W) n (assemble A U) (assemble B V) ≤
      budget n ε J (volume W) (min (volume W) q.cost) := by
  have hm := (Measure.restrict_apply_le (μ := volume) W _).trans a.measure_le
  have h := a.observe (ι := id) (U := U) (V := V) (ae_restrict_mem hw) hm hA hB n he hj herr hjump
  rw [Measure.restrict_apply_univ] at h
  exact h

end Aligned

variable [Fintype I] {f : Flow C E I} {g : Flow C F I}

def eulerian (f : Flow C E I) := assemble f.geo.cell (bulk f)

namespace Aligned

/-- A simultaneous estimate for the actual Eulerian values in all cells.
For a measurable difference on a finite window, the n=1 and n=2 bounds
control the L¹ and squared L² discrepancies (see Moving.Stable.lp). The
observation excludes singular measures supported on sheets. -/
theorem field_bound (a : Aligned W p q) (hw : MeasurableSet W)
    (hA : Represents W f.geo.cell p) (hB : Represents W g.geo.cell q.tree)
    (n : ℕ) (he : 0 ≤ ε) (hj : 0 ≤ J)
    (herr : ∀ᵐ x ∂volume.restrict W, ∀ d, x ∈ f.geo.cell d →
      dist (bulk f d x) (bulk g d x) ≤ ε)
    (hjump : ∀ᵐ x ∂volume.restrict W, ∀ d c, x ∈ g.geo.cell c →
      dist (bulk g d x) (bulk g c x) ≤ J) :
    (∀ᵐ x ∂volume.restrict W, ¬ q.uncertain x →
      dist (eulerian f x) (eulerian g x) ≤ ε) ∧
    moment (volume.restrict W) n (eulerian f) (eulerian g) ≤
      budget n ε J (volume W) (min (volume W) q.cost) :=
  a.assemble_bound hw hA hB n he hj herr hjump

/-- The three-dimensional spatial estimate at any specified time, including
an endpoint if the slice hypotheses hold there. It is independent of any
space-time a.e. coverage assertion. No cut may use the time axis. -/
theorem instant (a : Aligned W p q) (hs : q.spatial) (hw : MeasurableSet W)
    (t : ℝ) (hA : Classified (volume.restrict (slice t ⁻¹' W)) (slice t) f.geo.cell p)
    (hB : Classified (volume.restrict (slice t ⁻¹' W)) (slice t) g.geo.cell q.tree)
    (n : ℕ) (he : 0 ≤ ε) (hj : 0 ≤ J)
    (herr : ∀ᵐ y ∂volume.restrict (slice t ⁻¹' W), ∀ d, slice t y ∈ f.geo.cell d →
      dist (bulk f d (slice t y)) (bulk g d (slice t y)) ≤ ε)
    (hjump : ∀ᵐ y ∂volume.restrict (slice t ⁻¹' W), ∀ d c, slice t y ∈ g.geo.cell c →
      dist (bulk g d (slice t y)) (bulk g c (slice t y)) ≤ J) :
    (∀ᵐ y ∂volume.restrict (slice t ⁻¹' W), ¬ q.uncertain (slice t y) →
      dist (eulerian f (slice t y)) (eulerian g (slice t y)) ≤ ε) ∧
    moment (volume.restrict (slice t ⁻¹' W)) n (eulerian f ∘ slice t) (eulerian g ∘ slice t) ≤
      budget n ε J (volume (slice t ⁻¹' W)) (min (volume (slice t ⁻¹' W)) (q.total (sliceCost t))) := by
  have hm := (Measure.restrict_apply_le (μ := volume) (slice t ⁻¹' W) _).trans (a.slice_le hs t)
  have h := a.observe (ι := slice t) (U := bulk f) (V := bulk g)
    (ae_restrict_mem (hw.preimage (slice_cont t).measurable)) hm hA hB n he hj herr hjump
  rw [Measure.restrict_apply_univ] at h
  exact h

end Aligned

end Fields


section Parameters

/-- A family of graph tests with a common footprint, varying with a
parameter that may itself lie in an infinite-dimensional metric space. -/
structure Cut (B : Type*) where
  graph : B → Graph
  base : Set Vec
  measured : MeasurableSet base
  gain : Vec → ℝ

inductive Chart (B : Type*) (C : Type)
  | leaf (c : C)
  | split (k : Cut B) (l r : Chart B C)

variable {B : Type*} {C : Type}

def Chart.pattern (z : B) : Chart B C → Patch C
  | .leaf c => .leaf c
  | .split k l r => .split (k.graph z) (l.pattern z) (r.pattern z)

def Cut.guard (k : Cut B) (r : ℝ) : Guard :=
  ⟨k.base, k.measured, fun y => k.gain y * r⟩

def Chart.plan (a : B) (r : ℝ) : Chart B C → Plan C
  | .leaf c => .leaf c
  | .split k l u => .split (k.graph a) (k.guard r) (l.plan a r) (u.plan a r)

namespace Chart

theorem center (m : Chart B C) (a : B) (r : ℝ) :
    (m.plan a r).tree = m.pattern a := by
  induction m with
  | leaf => rfl
  | split k l u hl hu => simp only [Chart.plan,Plan.tree,Chart.pattern,hl,hu]

end Chart

open Metric
variable [PseudoMetricSpace B] {a z : B} {r L J : ℝ} {W : Set X} {m : Chart B C}

structure Controlled (W : Set X) (k : Cut B) (a : B) (r : ℝ) : Prop where
  fixed_axis : ∀ z ∈ closedBall a r, (k.graph z).n = (k.graph a).n
  footprint : W ⊆ column (k.graph a).n k.base
  nonneg : ∀ y ∈ k.base, 0 ≤ k.gain y
  response : ∀ z ∈ closedBall a r, ∀ y ∈ k.base,
    |(k.graph z).height y - (k.graph a).height y| ≤ k.gain y * dist z a

/-- Only the center tree is used to restrict the descendant windows. -/
def Stable (a : B) (r : ℝ) : Set X → Chart B C → Prop
  | _, .leaf _ => True
  | W, .split k l u => Controlled W k a r ∧
      Stable a r (W ∩ lower (k.graph a)) l ∧ Stable a r (W ∩ (lower (k.graph a))ᶜ) u

namespace Controlled

theorem tracks {k : Cut B} (h : Controlled W k a r) (hz : z ∈ closedBall a r) :
    Tracks W (k.graph z) (k.graph a) (k.guard r) :=
  ⟨h.fixed_axis z hz, h.footprint, fun y hy => (h.response z hz y hy).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) (h.nonneg y hy))⟩

end Controlled

namespace Stable

theorem aligned (h : Stable a r W m) (hz : z ∈ closedBall a r) :
    Aligned W (m.pattern z) (m.plan a r) := by
  induction m generalizing W with
  | leaf c => exact .leaf _ _
  | split k l u hl hu =>
    rw [Stable] at h
    rw [Chart.pattern,Chart.plan]
    exact .split (h.1.tracks hz) (hl h.2.1) (hu h.2.2)

end Stable

/-- State and label estimates throughout a parameter ball. The numerical
jump at its center is a separate input. Neither hypothesis requires
knowing which parameter solves the equations. -/
structure FieldControl {E I Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    [Fintype I] (μ : Measure Ω) (ι : Ω → X) (m : Chart B C) (f : B → Flow C E I)
    (a : B) (r L J : ℝ) : Prop where
  gain : 0 ≤ L
  jump : 0 ≤ J
  labels : ∀ z ∈ closedBall a r, Classified μ ι (f z).geo.cell (m.pattern z)
  response : ∀ z ∈ closedBall a r, ∀ᵐ y ∂μ, ∀ d, ι y ∈ (f z).geo.cell d →
    dist (bulk (f z) d (ι y)) (bulk (f a) d (ι y)) ≤ L * dist z a
  spread : ∀ᵐ y ∂μ, ∀ d c, ι y ∈ (f a).geo.cell c →
    dist (bulk (f a) d (ι y)) (bulk (f a) c (ι y)) ≤ J

variable {E I Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
  [Fintype I] {f : B → Flow C E I} {μ : Measure Ω} {ι : Ω → X}

namespace FieldControl

theorem center (h : FieldControl μ ι m f a r L J) (hr : 0 ≤ r) :
    Classified μ ι (f a).geo.cell (m.plan a r).tree := by
  rw [Chart.center]
  exact h.labels _ (mem_closedBall_self hr)

theorem error (h : FieldControl μ ι m f a r L J) (hz : z ∈ closedBall a r) :
    ∀ᵐ y ∂μ, ∀ d, ι y ∈ (f z).geo.cell d →
      dist (bulk (f z) d (ι y)) (bulk (f a) d (ι y)) ≤ L * r := by
  filter_upwards [h.response _ hz] with y hy
  exact fun d hd => (hy d hd).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) h.gain)

end FieldControl

variable [Fintype C]

namespace Stable

/-- Propagate a radius in parameter space to Eulerian space-time. -/
theorem field_bound (h : Stable a r W m) (hw : MeasurableSet W)
    (b : FieldControl (volume.restrict W) id m f a r L J)
    (hz : z ∈ closedBall a r) (n : ℕ) :
    (∀ᵐ x ∂volume.restrict W, ¬ (m.plan a r).uncertain x →
      dist (eulerian (f z) x) (eulerian (f a) x) ≤ L*r) ∧
    moment (volume.restrict W) n (eulerian (f z)) (eulerian (f a)) ≤
      budget n (L*r) J (volume W) (min (volume W) (m.plan a r).cost) := by
  have hr := dist_nonneg.trans (mem_closedBall.mp hz)
  exact (h.aligned hz).field_bound hw (b.labels _ hz) (b.center hr)
    n (mul_nonneg b.gain hr) b.jump (b.error hz) b.spread

theorem instant (h : Stable a r W m) (hw : MeasurableSet W)
    (sp : (m.plan a r).spatial) (t : ℝ)
    (b : FieldControl (volume.restrict (slice t ⁻¹' W)) (slice t) m f a r L J)
    (hz : z ∈ closedBall a r) (n : ℕ) :
    (∀ᵐ y ∂volume.restrict (slice t ⁻¹' W), ¬ (m.plan a r).uncertain (slice t y) →
      dist (eulerian (f z) (slice t y)) (eulerian (f a) (slice t y)) ≤ L*r) ∧
    moment (volume.restrict (slice t ⁻¹' W)) n (eulerian (f z) ∘ slice t)
      (eulerian (f a) ∘ slice t) ≤ budget n (L*r) J (volume (slice t ⁻¹' W))
        (min (volume (slice t ⁻¹' W)) ((m.plan a r).total (sliceCost t))) := by
  have hr := dist_nonneg.trans (mem_closedBall.mp hz)
  exact (h.aligned hz).instant sp hw t (b.labels _ hz) (b.center hr)
    n (mul_nonneg b.gain hr) b.jump (b.error hz) b.spread

end Stable

end Parameters


section Sharpness

/-- Two scalar plateaus separated by a graph. -/
def step (g : Graph) (J : ℝ) := (lower g).indicator (fun _ => J)

def shift (h : Graph) (δ : ℝ) : Graph :=
  ⟨h.n, fun y => h.height y + δ, h.smooth.add contDiff_const⟩

theorem sublevel_shift (h : Graph) {δ η : ℝ} (hδ : δ ≤ η) :
    lower (shift h δ) ⊆ lower (shift h η) := by
  intro x hx
  change x h.n - (h.height (project h.n x) + δ) ≤ 0 at hx
  change x h.n - (h.height (project h.n x) + η) ≤ 0
  linarith

theorem shift_nested (h : Graph) {δ : ℝ} (hδ : 0 ≤ δ) :
    lower h ⊆ lower (shift h δ) := by
  simpa [shift, add_zero] using sublevel_shift h hδ

variable {g h : Graph} {ε J : ℝ}

/-- When the truth has a higher interface and both branches have a common
error of the same sign, the full surcharge is unavoidable. -/
theorem step_distance (n : ℕ) (he : 0 ≤ ε) (hj : 0 ≤ J) (hl : lower h ⊆ lower g) (x : X) :
    ENNReal.ofReal (dist (step g J x + ε) (step h J x) ^ n) =
      ENNReal.ofReal (ε ^ n) + (changed g h).indicator
        (fun _ => ENNReal.ofReal ((ε + J) ^ n - ε ^ n)) x := by
  have hs : ENNReal.ofReal (ε ^ n) + ENNReal.ofReal ((ε + J) ^ n - ε ^ n) =
      ENNReal.ofReal ((ε + J) ^ n) := by
    rw [← ENNReal.ofReal_add (pow_nonneg he _)
      (sub_nonneg.mpr (pow_le_pow_left₀ he (le_add_of_nonneg_right hj) _)),
      add_sub_cancel]
  rw [Real.dist_eq]
  by_cases hh : x ∈ lower h
  · have hg := hl hh
    have hc : x ∉ changed g h := by simp [changed,mem_symmDiff,hg,hh]
    simp [step,indicator_of_mem hh,indicator_of_mem hg,indicator_of_not_mem hc,abs_of_nonneg he]
  by_cases hg : x ∈ lower g
  · have hc : x ∈ changed g h := mem_symmDiff.mpr (.inl ⟨hg,hh⟩)
    rw [indicator_of_mem hc,hs,step,step,indicator_of_mem hg,indicator_of_not_mem hh,sub_zero,
      add_comm J,abs_of_nonneg (add_nonneg he hj)]
  · have hc : x ∉ changed g h := by simp [changed,mem_symmDiff,hg,hh]
    simp [step,indicator_of_not_mem hh,indicator_of_not_mem hg,indicator_of_not_mem hc,abs_of_nonneg he]

theorem step_moment (μ : Measure X) (n : ℕ) (he : 0 ≤ ε) (hj : 0 ≤ J)
    (hl : lower h ⊆ lower g) :
    moment μ n (fun x => step g J x + ε) (step h J) =
      budget n ε J (μ univ) (μ (changed g h)) := by
  have hc : MeasurableSet (changed g h) := (lower_meas _).symmDiff (lower_meas _)
  unfold moment
  simp_rw [step_distance n he hj hl]
  rw [lintegral_add_left measurable_const,lintegral_const,lintegral_indicator hc,setLIntegral_const]
  rfl


/-- A finite observation strip between two displaced copies of h.
Its thickness is 2R when R is nonnegative. -/
def strip (h : Graph) (R : ℝ) (S : Set Vec) : Set X :=
  changed (shift h R) (shift h (-R)) ∩ column h.n S

theorem strip_meas (h : Graph) (R : ℝ) {S : Set Vec} (hs : MeasurableSet S) :
    MeasurableSet (strip h R S) :=
  ((lower_meas _).symmDiff (lower_meas _)).inter
    (hs.preimage (project_smooth h.n).continuous.measurable)

theorem shift_volume (h : Graph) (a b : ℝ) {S : Set Vec} (hs : MeasurableSet S) :
    volume (changed (shift h a) (shift h b) ∩ column h.n S) =
      ENNReal.ofReal |a - b| * volume S := by
  change volume (changed (shift h a) (shift h b) ∩ column (shift h b).n S) = _
  rw [change_volume (g := shift h a) (h := shift h b) rfl hs]
  simp only [shift, add_sub_add_left_eq_sub, setLIntegral_const]

theorem strip_volume (h : Graph) {R : ℝ} (hr : 0 ≤ R)
    {S : Set Vec} (hs : MeasurableSet S) :
    volume (strip h R S) = ENNReal.ofReal (2*R) * volume S := by
  rw [strip, shift_volume _ _ _ hs, sub_neg_eq_add, ← two_mul,abs_of_nonneg (by positivity)]

theorem shift_tracked (h : Graph) {R δ : ℝ} (hd : 0 ≤ δ) {S : Set Vec}
    (hs : MeasurableSet S) :
    Tracks (strip h R S) (shift h δ) h ⟨S,hs,fun _ => δ⟩ := by
  refine ⟨rfl,inter_subset_right,fun y _ => ?_⟩
  simp [shift,abs_of_nonneg hd]

theorem shift_mismatch (h : Graph) {R δ : ℝ} (hd : 0 ≤ δ) (hr : δ ≤ R)
    {S : Set Vec} (hs : MeasurableSet S) :
    (volume.restrict (strip h R S)) (changed (shift h δ) h) =
      ENNReal.ofReal δ * volume S := by
  have hg : changed (shift h δ) h ∩ strip h R S =
      changed (shift h δ) h ∩ column h.n S := by
    refine Subset.antisymm (fun _ hx => ⟨hx.1,hx.2.2⟩) ?_
    intro x hx
    refine ⟨hx.1,?_,hx.2⟩
    have hn : lower (shift h (-R)) ⊆ lower h := by
      simpa [shift] using sublevel_shift h (neg_nonpos.mpr (hd.trans hr))
    rcases mem_symmDiff.mp hx.1 with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact mem_symmDiff.mpr (.inl ⟨sublevel_shift h hr ha,mt (@hn x) hb⟩)
    · exact (hb (shift_nested h hd ha)).elim
  rw [Measure.restrict_apply' (strip_meas h R hs),hg,change_volume (g := shift h δ) (h := h) rfl hs]
  simp only [shift, add_sub_cancel_left, abs_of_nonneg hd, setLIntegral_const]

/-- Equality for every smooth graph and transverse footprint, even with a
nonzero smooth-branch error. This concerns geometric reconstruction of a
scalar step, without asserting that this step satisfies a PDE. -/
theorem sharp (h : Graph) {R δ : ℝ} (hd : 0 ≤ δ) (hr : δ ≤ R)
    {S : Set Vec} (hs : MeasurableSet S) (n : ℕ) (he : 0 ≤ ε) (hj : 0 ≤ J) :
    moment (volume.restrict (strip h R S)) n
        (fun x => step (shift h δ) J x + ε) (step h J) =
      budget n ε J (ENNReal.ofReal (2*R) * volume S) (ENNReal.ofReal δ * volume S) := by
  rw [step_moment _ n he hj (shift_nested h hd),Measure.restrict_apply_univ,
    strip_volume h (hd.trans hr) hs,shift_mismatch h hd hr hs]

end Sharpness

end Kasumi.Validation.Moving
end

#print axioms Kasumi.Validation.Moving.moment_le
#print axioms Kasumi.Validation.Moving.label_error
#print axioms Kasumi.Validation.Moving.label_bound
#print axioms Kasumi.Validation.Moving.assemble_eq
#print axioms Kasumi.Validation.Moving.assemble_error
#print axioms Kasumi.Validation.Moving.cells_bound
#print axioms Kasumi.Validation.Moving.lower_meas
#print axioms Kasumi.Validation.Moving.fibre_iff
#print axioms Kasumi.Validation.Moving.change_volume
#print axioms Kasumi.Validation.Moving.agree_off
#print axioms Kasumi.Validation.Moving.Tracks.locate
#print axioms Kasumi.Validation.Moving.Tracks.volume_le
#print axioms Kasumi.Validation.Moving.cube_cost
#print axioms Kasumi.Validation.Moving.from_markers
#print axioms Kasumi.Validation.Moving.slice_cont
#print axioms Kasumi.Validation.Moving.transverse_cont
#print axioms Kasumi.Validation.Moving.slice_swap
#print axioms Kasumi.Validation.Moving.slice_change
#print axioms Kasumi.Validation.Moving.Tracks.at_time
#print axioms Kasumi.Validation.Moving.first_change
#print axioms Kasumi.Validation.Moving.Aligned.locate
#print axioms Kasumi.Validation.Moving.Aligned.label
#print axioms Kasumi.Validation.Moving.Aligned.pull_bound
#print axioms Kasumi.Validation.Moving.Aligned.measure_le
#print axioms Kasumi.Validation.Moving.Aligned.slice_le
#print axioms Kasumi.Validation.Moving.Aligned.switch_bound
#print axioms Kasumi.Validation.Moving.covered
#print axioms Kasumi.Validation.Moving.Represents.cover
#print axioms Kasumi.Validation.Moving.Aligned.observe
#print axioms Kasumi.Validation.Moving.Aligned.assemble_bound
#print axioms Kasumi.Validation.Moving.Aligned.field_bound
#print axioms Kasumi.Validation.Moving.Aligned.instant
#print axioms Kasumi.Validation.Moving.Chart.center
#print axioms Kasumi.Validation.Moving.Controlled.tracks
#print axioms Kasumi.Validation.Moving.Stable.aligned
#print axioms Kasumi.Validation.Moving.FieldControl.center
#print axioms Kasumi.Validation.Moving.FieldControl.error
#print axioms Kasumi.Validation.Moving.Stable.field_bound
#print axioms Kasumi.Validation.Moving.Stable.instant
#print axioms Kasumi.Validation.Moving.sublevel_shift
#print axioms Kasumi.Validation.Moving.shift_nested
#print axioms Kasumi.Validation.Moving.step_distance
#print axioms Kasumi.Validation.Moving.step_moment
#print axioms Kasumi.Validation.Moving.strip_meas
#print axioms Kasumi.Validation.Moving.shift_volume
#print axioms Kasumi.Validation.Moving.strip_volume
#print axioms Kasumi.Validation.Moving.shift_tracked
#print axioms Kasumi.Validation.Moving.shift_mismatch
#print axioms Kasumi.Validation.Moving.sharp
