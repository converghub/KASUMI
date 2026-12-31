import wave_heat_rational
import wave_bound_spread
import wave_volume

/-! WP 53. Space-time and slice error for the full eleven-constituent state. Only the true and trial wave strengths have to be supersonic. The enclosing interval may reach below one. -/
noncomputable section

namespace Kasumi.Drive.Wave
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

variable {M Y Z a b x c r L J : ℝ} {p q : Active.Mixed} {W : Set X}

/-- Compare only two admissible states. The ball may meet the sonic point. -/
structure Pair (M Y Z b a x c r L J : ℝ) (W : Set X) : Prop where
  left : 1 < x
  center : 1 < c
  near : x ∈ closedBall c r
  gain : 0 ≤ L
  jump : 0 ≤ J
  smooth : ∀ p ∈ W, ∀ i, dist (bulk (field M Y Z b a x) i p)
    (bulk (field M Y Z b a c) i p) ≤ L*r
  spread : ∀ p ∈ W, ∀ i j, dist (bulk (field M Y Z b a c) i p)
    (bulk (field M Y Z b a c) j p) ≤ J

namespace Pair

variable (g : Pair M Y Z b a x c r L J W)
include g

theorem nonneg : 0 ≤ L*r :=
  mul_nonneg g.gain (dist_nonneg.trans (mem_closedBall.mp g.near))

set_option maxRecDepth 6144 in
theorem spacetime (hw : IsCompact W) (ht : ∀ p ∈ W, 0 ≤ p 0) (hb : 0 ≤ b) (ha : 0 ≤ a) :
    Accuracy id (volume.restrict W) (costVolume r W) M c r L J
      (field M Y Z b a x) (field M Y Z b a c) := by
  have h := (stable_plane M hw c r).aligned g.near
  have hl := classified M Y Z hw g.left b a
  have hr := classified M Y Z hw g.center b a
  rw [← Chart.center (chart M hw) c r] at hr
  have hι := ae_restrict_mem (μ := volume) hw.measurableSet
  have h₁ := fun n => h.field_bound (f := field M Y Z b a x) (g := field M Y Z b a c)
    hw.measurableSet hl hr n g.nonneg g.jump
    (hι.mono fun z hz i _ => g.smooth z hz i)
    (hι.mono fun z hz i j _ => g.spread z hz i j)
  constructor
  · filter_upwards [(h₁ 1).1] with p hp
    exact fun e => hp (fun hy => (not_le.mpr e) ((band_iff M hw c r _).mp hy))
  intro n hn
  have hm := (region_measurable M Y Z hw ht hb ha g.left).sub
    (region_measurable M Y Z hw ht hb ha g.center)
  have z := lp_from_moment hn (h₁ n).2 (finite_budget _ _ _ hw.measure_lt_top.ne _) hm
  rw [swept_volume] at z
  rw [Measure.restrict_apply_univ]
  exact z

set_option maxRecDepth 6144 in
theorem each_time (hw : IsCompact W) (ht : ∀ p ∈ W, 0 ≤ p 0) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (t : ℝ) :
    Accuracy (slice t) (volume.restrict (slice t ⁻¹' W)) (costSlice r W t) M c r L J
      (field M Y Z b a x) (field M Y Z b a c) := by
  have h := (stable_plane M hw c r).aligned g.near
  have hl := classified_slice M Y Z hw g.left b a t
  have hr := classified_slice M Y Z hw g.center b a t
  rw [← Chart.center (chart M hw) c r] at hr
  have hι := ae_restrict_mem (μ := volume) ((slice_cont t).measurable hw.measurableSet)
  have h₁ := fun n => h.instant (f := field M Y Z b a x) (g := field M Y Z b a c)
    (spatial M hw c r) hw.measurableSet t hl hr n g.nonneg g.jump
    (hι.mono fun z hz i _ => g.smooth _ hz i)
    (hι.mono fun z hz i j _ => g.spread _ hz i j)
  constructor
  · filter_upwards [(h₁ 1).1] with p hp
    exact fun e => hp (fun hy => (not_le.mpr e) ((band_iff M hw c r _).mp hy))
  intro n hn
  have hm := (section_measurable M Y Z hw ht hb ha g.left t).sub
    (section_measurable M Y Z hw ht hb ha g.center t)
  have z := lp_from_moment hn (h₁ n).2 (finite_budget _ _ _ (section_volume hw t) _) hm
  rw [swept_slice] at z
  rw [Measure.restrict_apply_univ]
  exact z

theorem full (hw : IsCompact W) (ht : ∀ p ∈ W, 0 ≤ p 0) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hp : Family M Y Z b a x p) :
    FieldReport M c r L J W p (field M Y Z b a c) :=
  report_transfer ⟨g.spacetime hw ht hb ha,g.each_time hw ht hb ha⟩
    (complete_family M Y Z hb ha (canonical M Y Z hb ha hp.1) hp) hw ht

end Pair

end Kasumi.Drive.Wave

namespace Kasumi.Drive.Wave
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

variable {M Y Z a b x c r L J : ℝ} {p q : Active.Mixed} {W : Set X}

variable {R V D : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Ω → X}
open Impact.Atlas

/-- Bounds for all moment orders, with a single data-dependent set of constants. -/
def Quality (μ : Measure Ω) (ι : Ω → X) (M c r L J V D : ℝ) (p q : Active.Mixed) :=
  (∀ᵐ y ∂μ, Outside M c r (ι y) → dist (eulerian p (ι y)) (eulerian q (ι y)) ≤ L*r) ∧
  ∀ n : ℕ, 0 < n →
    let u := eulerian p ∘ ι
    let v := eulerian q ∘ ι
    let bound := ENNReal.ofReal (allowance n (L*r) J V D)
    moment μ n u v ≤ bound ∧ MemLp (u-v) n μ ∧ eLpNorm (u-v) n μ ≤ bound ^ (1/(n:ℝ))

theorem quality_transfer {v : Active.Mixed} (h : Quality μ ι M c r L J V D p v)
    (he : Onset.SameFuture p q) (ht : ∀ᵐ y ∂μ, 0 ≤ ι y 0) :
    Quality μ ι M c r L J V D q v := by
  constructor
  · filter_upwards [h.1,ht] with y hy hy'
    rw [← same_eulerian he hy']
    exact hy
  intro n hn
  have e : eulerian p ∘ ι - eulerian v ∘ ι =ᵐ[μ] eulerian q ∘ ι - eulerian v ∘ ι := by
    filter_upwards [ht] with y hy
    exact congrArg (· - eulerian v (ι y)) (same_eulerian he hy)
  have g := h.2 n hn
  refine ⟨?_,⟨g.2.1.1.congr e,(eLpNorm_congr_ae e).symm.trans_lt g.2.1.2⟩,
    (eLpNorm_congr_ae e).symm.trans_le g.2.2⟩
  refine le_trans (le_of_eq ?_) g.1
  apply lintegral_congr_ae
  filter_upwards [ht] with y hy
  simp only [Function.comp_apply,same_eulerian he hy]

namespace Pair

variable (g : Pair M Y Z b a x c r L J W)
include g

set_option maxRecDepth 6144 in
theorem observe (hw : IsCompact W) (hι : ∀ᵐ y ∂μ, ι y ∈ W)
    (hv : 0 ≤ V) (hd : 0 ≤ D) (hm : μ univ ≤ ENNReal.ofReal V)
    (hb : μ (ι ⁻¹' displaced W ((chart M hw).pattern x) ((chart M hw).plan c r)) ≤ ENNReal.ofReal D)
    (hA : Classified μ ι (field M Y Z b a x).geo.cell ((chart M hw).pattern x))
    (hB : Classified μ ι (field M Y Z b a c).geo.cell ((chart M hw).pattern c))
    (hx : AEStronglyMeasurable (eulerian (field M Y Z b a x) ∘ ι) μ)
    (hc : AEStronglyMeasurable (eulerian (field M Y Z b a c) ∘ ι) μ) :
    Quality μ ι M c r L J V D (field M Y Z b a x) (field M Y Z b a c) := by
  rw [← Chart.center (chart M hw) c r] at hB
  have align := (stable_plane M hw c r).aligned g.near
  have h := fun n => align.observe (U := bulk (field M Y Z b a x))
    (V := bulk (field M Y Z b a c)) hι hb hA hB n g.nonneg g.jump
    (hι.mono fun z hz i _ => g.smooth (ι z) hz i)
    (hι.mono fun z hz i j _ => g.spread (ι z) hz i j)
  constructor
  · filter_upwards [(h 1).1] with y hy
    exact fun e => hy (fun z => (not_le.mpr e) ((band_iff M hw c r _).mp z))
  intro n hn
  have bound := (h n).2.trans (majorize n g.nonneg g.jump hv hd hm le_rfl)
  exact ⟨bound,lp_from_moment hn bound ENNReal.ofReal_ne_top (hx.sub hc)⟩

theorem radius_nonnegative : 0 ≤ r := dist_nonneg.trans (mem_closedBall.mp g.near)

theorem admissible : x ∈ interval c r := ⟨g.left,g.near⟩

set_option maxRecDepth 6144 in
theorem integrated (hw : IsCompact W) (ht : ∀ p ∈ W, 0 ≤ p 0) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hR : 0 ≤ R) (h : W ⊆ box R) (hp : Family M Y Z b a x p) :
    Quality (volume.restrict W) id M c r L J (R*(2*R)^3) (total M c r R) p
      (field M Y Z b a c) := by
  have hι := ae_restrict_mem (μ := volume) hw.measurableSet
  refine quality_transfer ?_ (complete_family M Y Z hb ha (canonical M Y Z hb ha hp.1) hp)
    (hι.mono ht)
  exact g.observe hw hι (by positivity) (total_nonnegative M R g.center g.radius_nonnegative)
    (volume_upper hR h) (swept_bound hw h hR g.center g.radius_nonnegative g.admissible M)
    (classified M Y Z hw g.left b a) (classified M Y Z hw g.center b a)
    (region_measurable M Y Z hw ht hb ha g.left) (region_measurable M Y Z hw ht hb ha g.center)

set_option maxRecDepth 6144 in
theorem spatially (hw : IsCompact W) (ht : ∀ p ∈ W, 0 ≤ p 0) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hR : 0 ≤ R) (h : W ⊆ box R) (hp : Family M Y Z b a x p)
    (t : ℝ) (hd : atTime M c r R t ≤ D) :
    Quality (volume.restrict (slice t ⁻¹' W)) (slice t) M c r L J ((2*R)^3) D p
      (field M Y Z b a c) := by
  have hι := ae_restrict_mem (μ := volume) ((slice_cont t).measurable hw.measurableSet)
  have i := (section_size g.center g.radius_nonnegative hR M t).1.trans hd
  have j := section_bound_exact hw h hR g.center g.radius_nonnegative g.admissible M t
  refine quality_transfer ?_ (complete_family M Y Z hb ha (canonical M Y Z hb ha hp.1) hp)
    (hι.mono fun z hz => ht (slice t z) hz)
  exact g.observe hw hι (by positivity) i (slice_upper hR h t)
    (j.trans (ENNReal.ofReal_le_ofReal hd)) (classified_slice M Y Z hw g.left b a t)
    (classified_slice M Y Z hw g.center b a t) (section_measurable M Y Z hw ht hb ha g.left t)
    (section_measurable M Y Z hw ht hb ha g.center t)

end Pair

end Kasumi.Drive.Wave

namespace Kasumi.Drive.Wave
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

variable {M Y Z a b x c r L J : ℝ} {p q : Active.Mixed} {W : Set X}

variable {R s t l u : ℝ}

theorem cast_ramp (s : ℚ) : ((ramp s : ℚ) : ℝ) = ramp (s:ℝ) := by
  by_cases h : s ≤ 1
  · have i : (s:ℝ) ≤ 1 := by exact_mod_cast h
    simp [ramp,h,i]
  have i : ¬ (s:ℝ) ≤ 1 := by exact_mod_cast h
  simp [ramp,h,i]

theorem cast_area (s : ℚ) : ((area s : ℚ) : ℝ) = area (s:ℝ) := by
  by_cases h : 0 ≤ s
  · have i : (0:ℝ) ≤ s := by exact_mod_cast h
    simp [area,h,i,cast_ramp]
  have i : ¬ (0:ℝ) ≤ s := by exact_mod_cast h
  simp [area,h,i,cast_ramp]

theorem cast_clipped (R s : ℚ) : ((clipped R s : ℚ) : ℝ) = clipped (R:ℝ) (s:ℝ) := by
  simp [clipped]

theorem cast_maximum (s u : ℚ) : ((maximum s u : ℚ) : ℝ) = maximum (s:ℝ) (u:ℝ) := by
  unfold maximum
  split_ifs <;> simp [cast_clipped] <;> norm_cast at *

theorem cast_total (M c r R : ℚ) : ((total M c r R : ℚ) : ℝ) = total (M:ℝ) c r R := by
  simp only [total,reach,start,Rat.cast_mul,Rat.cast_max,Rat.cast_pow,Rat.cast_one,
    Rat.cast_ofNat,cast_area,Rat.cast_sub,Rat.cast_add]

theorem cast_instant (M c r R : ℚ) : ((instant M c r R : ℚ) : ℝ) = instant (M:ℝ) c r R := by
  simp only [instant,window,start,Rat.cast_mul,Rat.cast_max,Rat.cast_pow,Rat.cast_one,
    Rat.cast_ofNat,cast_maximum,Rat.cast_sub,Rat.cast_add]

theorem cast_fixed (M c r R t : ℚ) : ((atTime M c r R t : ℚ) : ℝ) = atTime (M:ℝ) c r R t := by
  by_cases h : 0 ≤ t ∧ t ≤ R
  · have i : (0:ℝ) ≤ (t:ℝ) ∧ (t:ℝ) ≤ (R:ℝ) := by exact_mod_cast h
    rw [atTime,if_pos h,atTime,if_pos i]
    simp only [reach,start,Rat.cast_mul,Rat.cast_max,Rat.cast_pow,Rat.cast_one,
      Rat.cast_ofNat,cast_clipped,Rat.cast_sub,Rat.cast_add]
  have i : ¬((0:ℝ) ≤ (t:ℝ) ∧ (t:ℝ) ≤ (R:ℝ)) := by exact_mod_cast h
  rw [atTime,if_neg h,atTime,if_neg i,Rat.cast_zero]

theorem cast_whole (n : ℕ) (M c r L J R : ℚ) :
    ((whole n M c r L J R : ℚ) : ℝ) =
    allowance n ((L:ℝ)*r) J ((R:ℝ)*(2*R)^3) (total (M:ℝ) c r R) := by
  simp [whole,allowance,cast_total]

theorem cast_each (n : ℕ) (M c r L J R : ℚ) :
    ((eachSlice n M c r L J R : ℚ) : ℝ) =
    allowance n ((L:ℝ)*r) J ((2*(R:ℝ))^3) (instant (M:ℝ) c r R) := by
  simp [eachSlice,allowance,cast_instant]

theorem cast_at (n : ℕ) (M c r L J R t : ℚ) :
    ((fixedSlice n M c r L J R t : ℚ) : ℝ) =
    allowance n ((L:ℝ)*r) J ((2*(R:ℝ))^3) (atTime (M:ℝ) c r R t) := by
  simp [fixedSlice,allowance,cast_fixed]

end Kasumi.Drive.Wave

namespace Kasumi.Drive.Wave
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

variable {M Y Z a b x c r L J : ℝ} {p q : Active.Mixed} {W : Set X}

variable {R s t l u : ℝ}

variable {S P E D : ℚ}

theorem pair (site : ∀ z ∈ W, Bound.Point S P E M Y Z b a z) (hx : 1 < x) (hc : 1 < c)
    (hu : c+r ≤ (S:ℝ)) (hd : c-1 ≤ (D:ℝ)) (he : |x-c| ≤ r) :
    Pair M Y Z b a x c r (Bound.gain S P E) (Bound.refinedJump S P E D) W := by
  have hr := (abs_nonneg _).trans he
  have h₀ : c ∈ Bound.strengths S := ⟨hc,by linarith⟩
  have h₁ : x ∈ Bound.strengths S := ⟨hx,by linarith [(abs_le.mp he).2]⟩
  refine ⟨hx,hc,mem_closedBall.mpr (by rwa [Real.dist_eq]),Bound.gain_nonneg _ _ _,?_,?_,?_⟩
  · rw [Bound.refinedJump,Rat.cast_min]
    exact le_min (Bound.jump_nonneg _ _ _) (by simp)
  · intro z hz i
    exact (Bound.state_rate (site z hz) i h₁ h₀).trans
      (mul_le_mul_of_nonneg_left (by rwa [Real.dist_eq]) (Bound.gain_nonneg _ _ _))
  intro z hz i j
  rw [Bound.refinedJump,Rat.cast_min,Rat.cast_max]
  have g : Bound.Spread.Event S P E D M Y Z b a z c := ⟨site z hz,h₀,hd⟩
  exact le_min (Bound.state_spread (site z hz) i j h₀)
    (le_max_of_le_right (Bound.Spread.side_bound g i j))

structure Score (M c r R L J : ℝ) (W : Set X) (p q : Active.Mixed) : Prop where
  field : FieldReport M c r L J W p q
  integrated : Quality (volume.restrict W) id M c r L J (R*(2*R)^3) (total M c r R) p q
  each : ∀ t, Quality (volume.restrict (slice t ⁻¹' W)) (slice t) M c r L J
    ((2*R)^3) (instant M c r R) p q
  fixed : ∀ t, Quality (volume.restrict (slice t ⁻¹' W)) (slice t) M c r L J
    ((2*R)^3) (atTime M c r R t) p q

theorem score (g : Pair M Y Z b a x c r L J W) (hw : IsCompact W) (ht : ∀ p ∈ W, 0 ≤ p 0)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hR : 0 ≤ R) (h : W ⊆ closedBall 0 R)
    (hp : Family M Y Z b a x p) : Score M c r R L J W p (field M Y Z b a c) := by
  have k := to_box h ht
  exact ⟨g.full hw ht hb ha hp,g.integrated hw ht hb ha hR k hp,
    fun t => g.spatially hw ht hb ha hR k hp t (section_size g.center g.radius_nonnegative hR M t).2,fun t => g.spatially hw ht hb ha hR k hp t le_rfl⟩

/-- The radius may intersect the sonic transition. Only the two physical strengths
must be strictly above one. -/
theorem rated {R c r : ℚ}
    (hw : IsCompact W) (ht : ∀ p ∈ W, 0 ≤ p 0) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hR : 0 ≤ R) (h : W ⊆ closedBall (0:X) R) (hP : (|Z|+|Y|)*R ≤ P)
    (hS : R ≤ S) (hm : |M| ≤ S) (h₁ : b ≤ S) (h₂ : a ≤ S)
    (hc : 1 < c) (hu : c+r ≤ S) (he : |x-c| ≤ r) (hp : Family M Y Z b a x p) :
    Score M c r R (Bound.gain S P (Bound.roundedExp P))
      (Bound.refinedJump S P (Bound.roundedExp P) (c-1)) W p (field M Y Z b a c) := by
  have hv : (0:ℝ) ≤ R := by exact_mod_cast hR
  have hu' : (c:ℝ)+r ≤ S := by exact_mod_cast hu
  have hc' : (1:ℝ) < (c:ℝ) := by exact_mod_cast hc
  have j := Heating.support_box Y Z hv h hP
  refine score (pair ?_ hp.1 hc' hu' (by push_cast; exact le_rfl) he) hw ht hb ha hv h hp
  intro z hz
  have hr := (abs_nonneg _).trans he
  have hP' : 0 ≤ P := by exact_mod_cast j.phase_nonneg
  exact ⟨by linarith,hm,(abs_of_nonneg hb).le.trans h₁,(abs_of_nonneg ha).le.trans h₂,
    ht z hz,fun i => (Heating.coordinate_bound h z hz i).trans (Rat.cast_le.mpr hS),
    j.transverse z hz,Bound.roundedExp_ge hP'⟩

namespace Score

variable {M c r R L J : ℚ} (g : Score M c r R L J W p q)
include g

theorem space_time (n : ℕ) (hn : 0 < n) :
    moment (volume.restrict W) n (eulerian p) (eulerian q) ≤
      ENNReal.ofReal ((whole n M c r L J R : ℚ) : ℝ) := by
  rw [cast_whole]
  exact (g.integrated.2 n hn).1

theorem arbitrary_time (n : ℕ) (hn : 0 < n) (t : ℝ) :
    moment (volume.restrict (slice t ⁻¹' W)) n (eulerian p ∘ slice t) (eulerian q ∘ slice t) ≤
      ENNReal.ofReal ((eachSlice n M c r L J R : ℚ) : ℝ) := by
  rw [cast_each]
  exact ((g.each t).2 n hn).1

theorem specified_time (n : ℕ) (hn : 0 < n) (t : ℚ) :
    moment (volume.restrict (slice t ⁻¹' W)) n (eulerian p ∘ slice t) (eulerian q ∘ slice t) ≤
      ENNReal.ofReal ((fixedSlice n M c r L J R t : ℚ) : ℝ) := by
  rw [cast_at]
  exact ((g.fixed t).2 n hn).1

end Score

end Kasumi.Drive.Wave

end

#print axioms Kasumi.Drive.Wave.Pair.nonneg
#print axioms Kasumi.Drive.Wave.Pair.spacetime
#print axioms Kasumi.Drive.Wave.Pair.each_time
#print axioms Kasumi.Drive.Wave.Pair.full
#print axioms Kasumi.Drive.Wave.quality_transfer
#print axioms Kasumi.Drive.Wave.Pair.observe
#print axioms Kasumi.Drive.Wave.Pair.radius_nonnegative
#print axioms Kasumi.Drive.Wave.Pair.admissible
#print axioms Kasumi.Drive.Wave.Pair.integrated
#print axioms Kasumi.Drive.Wave.Pair.spatially
#print axioms Kasumi.Drive.Wave.cast_ramp
#print axioms Kasumi.Drive.Wave.cast_area
#print axioms Kasumi.Drive.Wave.cast_clipped
#print axioms Kasumi.Drive.Wave.cast_maximum
#print axioms Kasumi.Drive.Wave.cast_total
#print axioms Kasumi.Drive.Wave.cast_instant
#print axioms Kasumi.Drive.Wave.cast_fixed
#print axioms Kasumi.Drive.Wave.cast_whole
#print axioms Kasumi.Drive.Wave.cast_each
#print axioms Kasumi.Drive.Wave.cast_at
#print axioms Kasumi.Drive.Wave.pair
#print axioms Kasumi.Drive.Wave.score
#print axioms Kasumi.Drive.Wave.rated
#print axioms Kasumi.Drive.Wave.Score.space_time
#print axioms Kasumi.Drive.Wave.Score.arbitrary_time
#print axioms Kasumi.Drive.Wave.Score.specified_time
