import drive_motion

/-! WP53. Signed laboratory tests on a moving partition.

The first moment of the time coordinate of the projected test support
measures the moving portion of the two cells. This gives distinct
contributions for changes within a cell and changes due to migration.
Integrals on the moving plane are pulled back to one fixed projection.
The bounds include the displacement of the test along the plane. -/
noncomputable section
namespace Kasumi.Drive.Heating
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

section

/-- Sweep per unit change in the relative Mach number, projected along
the propagation direction. -/
def area (W : Set X) : ℝ := ∫ y in footprint W, |y 0|

theorem weighted (W : Set X) :
    area W = (∫⁻ y in footprint W, ENNReal.ofReal |y 0|).toReal :=
  integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (continuous_apply (0 : Axis)).abs.aestronglyMeasurable

theorem area_nonneg (W : Set X) : 0 ≤ area W := by
  rw [weighted]
  exact ENNReal.toReal_nonneg

theorem area_finite {W : Set X} (hw : IsCompact W) :
    (∫⁻ y in footprint W, ENNReal.ofReal |y 0|) ≠ ⊤ := by
  have hi : IntegrableOn (fun y : Vec => |y 0|) (footprint W) volume :=
    (continuous_apply (0 : Axis)).abs.continuousOn.integrableOn_compact (compact_footprint hw)
  have h := (hasFiniteIntegral_iff_enorm.mp hi.hasFiniteIntegral).ne
  simpa only [← ofReal_norm_eq_enorm, Real.norm_eq_abs, abs_abs] using h

theorem linear_volume {W : Set X} (hw : IsCompact W) (r : ℝ) :
    costVolume r W = ENNReal.ofReal (area W * r) := by
  rw [costVolume, ENNReal.ofReal_mul (area_nonneg W), weighted,
    ENNReal.ofReal_toReal (area_finite hw)]
  simp only [ENNReal.ofReal_mul (abs_nonneg _)]
  exact lintegral_mul_const' _ _ ENNReal.ofReal_ne_top

theorem budget_one {W : Set X} (hw : IsCompact W) {L J r : ℝ}
    (hl : 0 ≤ L) (hj : 0 ≤ J) (hr : 0 ≤ r) :
    (budget 1 (L*r) J (volume W) (min (volume W) (costVolume r W))).toReal ≤
      (L * volume.real W + J * area W) * r := by
  have hv : volume W ≠ ⊤ := hw.measure_lt_top.ne
  have hm : min (volume W) (costVolume r W) ≠ ⊤ :=
    ne_top_of_le_ne_top hv (min_le_left _ _)
  simp only [budget,pow_one,add_sub_cancel_left,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg hl hr),ENNReal.toReal_ofReal hj]
  have h : (min (volume W) (costVolume r W)).toReal ≤ area W * r := by
    rw [linear_volume hw r]
    have e := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (min_le_right (volume W) (ENNReal.ofReal (area W * r)))
    rwa [ENNReal.toReal_ofReal (mul_nonneg (area_nonneg W) hr)] at e
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hj)).trans_eq ?_
  rw [Measure.real]
  ring

theorem integral_difference {W : Set X} {u v : Scalar}
    (hu : IntegrableOn u W volume) (hv : IntegrableOn v W volume) :
    |(∫ p in W, u p) - ∫ p in W, v p| ≤ (moment (volume.restrict W) 1 u v).toReal := by
  rw [← integral_sub hu hv,← Real.norm_eq_abs]
  simp only [moment,pow_one,dist_eq_norm]
  exact norm_integral_le_lintegral_norm _

end

section

/-- All slices use the original laboratory coordinates. -/
def shape (M x : ℝ) := MovingGraph.geometry (Shock.plane (M-(wave x).Q))

variable (M : ℝ) {l u x y : ℝ} {W : Set X} {ψ : Scalar} {f : ℝ → Bool → Scalar}

def PairControl (S : Set ℝ) (W : Set X) (f : ℝ → Bool → Scalar) (L J : ℝ) :=
  0 ≤ L ∧ 0 ≤ J ∧
  (∀ c p, p ∈ W → ∀ x ∈ S, ∀ y ∈ S, dist (f x c p) (f y c p) ≤ L * |x-y|) ∧
  (∀ c d p, p ∈ W → ∀ y ∈ S, dist (f y c p) (f y d p) ≤ J)

theorem pair_controls (hw : IsCompact W)
    (hf : ∀ z ∈ Icc l u ×ˢ W, ∀ c, ContDiffAt ℝ 1 (fun p : ℝ × X => f p.1 c p.2) z) :
    ∃ L J, PairControl (Icc l u) W f L J :=
  compact_sides (f := fun p : ℝ × X => fun c => f p.1 c p.2)
    hw fun z hz => contDiffAt_pi.mpr (hf z hz)

theorem controls_weighted {L J m : ℝ} (h : PairControl (Icc l u) W f L J) (hm : 0 ≤ m)
    (hψ : ∀ p ∈ W, |ψ p| ≤ m) :
    PairControl (Icc l u) W (fun x c p => f x c p * ψ p) (L*m) (J*m) := by
  refine ⟨mul_nonneg h.1 hm,mul_nonneg h.2.1 hm,?_,?_⟩
  · intro c p hp x hx y hy
    rw [Real.dist_eq,← sub_mul,abs_mul,← Real.dist_eq,mul_right_comm]
    exact mul_le_mul (h.2.2.1 c p hp x hx y hy) (hψ p hp) (abs_nonneg _)
      (mul_nonneg h.1 (abs_nonneg _))
  intro c d p hp y hy
  rw [Real.dist_eq,← sub_mul,abs_mul,← Real.dist_eq]
  exact mul_le_mul (h.2.2.2 c d p hp y hy) (hψ p hp) (abs_nonneg _) h.2.1

theorem assemble_moment {L J : ℝ} (hl : 1 < l) (hw : IsCompact W)
    (hc : PairControl (Icc l u) W f L J) (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) :
    moment (volume.restrict W) 1 (assemble (shape M x).cell (f x))
      (assemble (shape M y).cell (f y)) ≤
    budget 1 (L * |x-y|) J (volume W) (min (volume W) (costVolume |x-y| W)) := by
  let r := |x-y|
  let m := chart M hw
  have ht := (stable_plane M hw y r).aligned (z := x)
    (mem_closedBall.mpr (Real.dist_eq x y).le)
  have ha : Represents W (shape M x).cell (m.pattern x) :=
    classified M 0 0 hw (hl.trans_le hx.1) 0 0
  have hb : Represents W (shape M y).cell (m.plan y r).tree := by
    rw [Chart.center]
    exact classified M 0 0 hw (hl.trans_le hy.1) 0 0
  have h₁ : ∀ᵐ z ∂volume.restrict W, ∀ d, z ∈ (shape M x).cell d →
      dist (f x d z) (f y d z) ≤ L * r := by
    filter_upwards [ae_restrict_mem hw.measurableSet] with z hz using
      fun d _ => hc.2.2.1 d z hz x hx y hy
  have h₂ : ∀ᵐ z ∂volume.restrict W, ∀ d c, z ∈ (shape M y).cell c →
      dist (f y d z) (f y c z) ≤ J := by
    filter_upwards [ae_restrict_mem hw.measurableSet] with z hz using
      fun d c _ => hc.2.2.2 d c z hz y hy
  have h := (ht.assemble_bound hw.measurableSet ha hb 1
    (mul_nonneg hc.1 (abs_nonneg _)) hc.2.1 h₁ h₂).2
  rw [swept_volume] at h
  exact h

theorem cell_measurable (x : ℝ) (c : Bool) : MeasurableSet ((shape M x).cell c) :=
  (MovingGraph.cells_open _ c).measurableSet

theorem assemble_integral (hw : IsCompact W) (x : ℝ) (v : Bool → Scalar)
    (hc : ∀ c, Continuous (v c)) (hs : ∀ c p, p ∉ W → v c p = 0) :
    IntegrableOn (assemble (shape M x).cell v) W volume ∧
    (∫ p in W, assemble (shape M x).cell v p) =
      ∑ c, ∫ p in (shape M x).cell c, v c p := by
  have hi (c : Bool) : Integrable (((shape M x).cell c).indicator (v c)) volume :=
    ((hc c).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hw (hs c))).indicator (cell_measurable M x c)
  refine ⟨(integrable_finset_sum _ (fun c _ => hi c)).integrableOn,?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · unfold assemble
    rw [integral_finset_sum _ (fun c _ => hi c)]
    exact Finset.sum_congr rfl fun c _ => integral_indicator (cell_measurable M x c)
  intro p hp
  exact Finset.sum_eq_zero fun c _ => by simp [Set.indicator,hs c p hp]

end

section

def Varies (S : Set ℝ) (f : ℝ → ℝ) (K : ℝ) :=
  0 ≤ K ∧ ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ K * |x-y|

def ControlledOn (S : Set ℝ) (f : ℝ → ℝ) := ∃ K, Varies S f K

theorem varies_constant (S : Set ℝ) (v : ℝ) : Varies S (fun _ => v) 0 :=
  ⟨le_rfl, fun _ _ _ _ => by simp⟩

theorem varies_congr {S : Set ℝ} {f g : ℝ → ℝ} {K : ℝ}
    (h : Varies S f K) (e : EqOn f g S) : Varies S g K := by
  refine ⟨h.1,fun x hx y hy => ?_⟩
  rw [← e hx,← e hy]
  exact h.2 x hx y hy

theorem controlled_congr {S : Set ℝ} {f g : ℝ → ℝ}
    (h : ControlledOn S f) (e : EqOn f g S) : ControlledOn S g := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,varies_congr hk e⟩

theorem controlled_sub {S : Set ℝ} {f g : ℝ → ℝ}
    (a : ControlledOn S f) (b : ControlledOn S g) : ControlledOn S (fun x => f x-g x) := by
  obtain ⟨k,hk⟩ := a
  obtain ⟨l,hl⟩ := b
  refine ⟨k+l,add_nonneg hk.1 hl.1,fun x hx y hy => ?_⟩
  rw [sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hk.2 x hx y hy) (hl.2 x hx y hy))

theorem controlled_neg {S : Set ℝ} {f : ℝ → ℝ} (a : ControlledOn S f) :
    ControlledOn S (fun x => -f x) := by
  simpa only [zero_sub] using controlled_sub ⟨_,varies_constant S 0⟩ a

variable (M : ℝ) {l u x y : ℝ} {W : Set X} {ψ : Scalar} {f : ℝ → Bool → Scalar}

def bulkRate (W : Set X) (L J m : ℝ) :=
  (L*m) * volume.real W + (J*m) * area W

theorem weighted_body {L J m : ℝ} (hl : 1 < l) (hw : IsCompact W)
    (hψ : Continuous ψ) (hs : Function.support ψ ⊆ W) (hm : 0 ≤ m)
    (hmax : ∀ p ∈ W, |ψ p| ≤ m) (hc : PairControl (Icc l u) W f L J)
    (hf : ∀ q ∈ Icc l u, ∀ c, Continuous (f q c)) :
    Varies (Icc l u) (fun x => (shape M x).body ψ (f x)) (bulkRate W L J m) := by
  let v (q : ℝ) (c : Bool) (p : X) := f q c p * ψ p
  have e (q : ℝ) (hq : q ∈ Icc l u) :=
    assemble_integral M hw q (v q) (fun c => (hf q hq c).mul hψ) (by
      intro c p hp
      have hz : ψ p = 0 := by
        by_contra h
        exact hp (hs h)
      simp [v,hz])
  have hwc := controls_weighted hc hm hmax
  refine ⟨add_nonneg (mul_nonneg hwc.1 measureReal_nonneg)
    (mul_nonneg hwc.2.1 (area_nonneg W)),fun x hx y hy => ?_⟩
  have hM := assemble_moment M hl hw hwc hx hy
  have r := integral_difference (e x hx).1 (e y hy).1
  rw [(e x hx).2,(e y hy).2] at r
  exact (r.trans (ENNReal.toReal_mono
    (finite_budget _ _ _ hw.measure_lt_top.ne _) hM)).trans
      (budget_one hw hwc.1 hwc.2.1 (abs_nonneg _))

theorem density_continuous (hf : ∀ z : ℝ × X, 1 < z.1 → ∀ c,
    ContDiffAt ℝ 1 (fun p : ℝ × X => f p.1 c p.2) z) (hx : 1 < x) (c : Bool) :
    Continuous (f x c) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (hf (x,p) hx c).continuousAt.comp
    (show ContinuousAt (fun p : X => (x,p)) p from continuousAt_const.prodMk_nhds continuousAt_id)

theorem moving_body (hl : 1 < l) (hc : Continuous ψ) (hψ : HasCompactSupport ψ)
    (hf : ∀ z : ℝ × X, 1 < z.1 → ∀ c,
      ContDiffAt ℝ 1 (fun p : ℝ × X => f p.1 c p.2) z) :
    ControlledOn (Icc l u) (fun x => (shape M x).body ψ (f x)) := by
  have hw : IsCompact (tsupport ψ) := hψ
  obtain ⟨m,hm⟩ := hw.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨L,J,h⟩ := pair_controls (f := f) (l := l) (u := u) hw
    fun p hp => hf p (hl.trans_le hp.1.1)
  exact ⟨_,weighted_body M hl hw hc (subset_tsupport ψ) (le_max_right m 0)
    (fun p hp => (Real.norm_eq_abs _).symm.trans_le
      ((hm p hp).trans (le_max_left _ _))) h
    (fun _ hq => density_continuous hf (hl.trans_le hq.1))⟩

end

section

variable (M : ℝ) {l u x : ℝ} {φ : Scalar} {f : ℝ → Vec → ℝ}

def point (M x : ℝ) (y : Vec) := (shape M x).point y

theorem project (x : ℝ) (y : Vec) : Impact.Atlas.project 1 (point M x y) = y :=
  Impact.Atlas.project_ins 1 ((M-(wave x).Q)*y 0) y

theorem point_smooth {z : ℝ × Vec} (hz : 1 < z.1) :
    ContDiffAt ℝ 1 (fun p : ℝ × Vec => point M p.1 p.2) z := by
  have hq : ContDiffAt ℝ 1 (fun p : ℝ × Vec => (wave p.1).Q) z := by
    refine contDiffAt_fst.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hz)] with p hp using wave_Q hp
  have hc (j : Axis) : ContDiffAt ℝ 1 (fun p : ℝ × Vec => p.2 j) z :=
    (contDiff_apply ℝ ℝ j).contDiffAt.comp z contDiffAt_snd
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i
  · exact hc 0
  · exact (contDiffAt_const.sub hq).mul (hc 0)
  · exact hc 1
  · exact hc 2

def sampled (M : ℝ) (φ : Scalar) (f : ℝ → Vec → ℝ) (x : ℝ) (y : Vec) :=
  f x y * φ (point M x y)

theorem sheet_integral (x : ℝ) (φ : Scalar) (f : ℝ → Vec → ℝ) :
    (shape M x).sheet φ (f x) = ∫ y in footprint (tsupport φ), sampled M φ f x y := by
  rw [Geometry.sheet, show (shape M x).surface = volume from Shock.plane_surface _]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hz : φ (point M x y) = 0 := by
    by_contra hn
    exact hy ⟨_,subset_tsupport φ hn,project M x y⟩
  exact mul_eq_zero_of_right _ hz

theorem weighted_sheet {L : ℝ} (t : Test univ φ) (hL : 0 ≤ L)
    (hg : ∀ x ∈ Icc l u, Continuous (sampled M φ f x))
    (hd : ∀ p ∈ footprint (tsupport φ), ∀ x ∈ Icc l u, ∀ y ∈ Icc l u,
      dist (sampled M φ f x p) (sampled M φ f y p) ≤ L * |x-y|) :
    Varies (Icc l u) (fun x => (shape M x).sheet φ (f x))
      (L * volume.real (footprint (tsupport φ))) := by
  have hw := compact_footprint t.compact
  refine ⟨mul_nonneg hL measureReal_nonneg,fun x hx y hy => ?_⟩
  change |(shape M x).sheet φ (f x) - (shape M y).sheet φ (f y)| ≤ _
  rw [sheet_integral M x φ f,sheet_integral M y φ f,← integral_sub
    (ContinuousOn.integrableOn_compact hw (hg x hx).continuousOn)
    (ContinuousOn.integrableOn_compact hw (hg y hy).continuousOn),
    ← Real.norm_eq_abs,mul_right_comm L]
  refine norm_setIntegral_le_of_norm_le_const hw.measure_lt_top fun p hp => ?_
  rw [← dist_eq_norm]
  exact hd p hp x hx y hy

theorem moving_sheet (hl : 1 < l) (t : Test univ φ)
    (hf : ∀ z : ℝ × Vec, 1 < z.1 →
      ContDiffAt ℝ 1 (fun p : ℝ × Vec => f p.1 p.2) z) :
    ControlledOn (Icc l u) (fun x => (shape M x).sheet φ (f x)) := by
  have h (z : ℝ × Vec) (hz : 1 < z.1) :
      ContDiffAt ℝ 1 (fun p : ℝ × Vec => sampled M φ f p.1 p.2) z :=
    (hf z hz).mul (t.smooth.contDiffAt.comp z (point_smooth M hz))
  obtain ⟨L,_,hL,_,hd,_⟩ := compact_sides (l := l) (u := u)
    (f := fun p : ℝ × Vec => fun _ : Unit => sampled M φ f p.1 p.2)
    (compact_footprint t.compact) fun p hp => contDiffAt_pi.mpr fun _ => h p (hl.trans_le hp.1.1)
  refine ⟨_,weighted_sheet M t hL ?_ (hd ())⟩
  intro q hq
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (h (q,p) (hl.trans_le hq.1)).continuousAt.comp
    (show ContinuousAt (fun p : Vec => (q,p)) p from continuousAt_const.prodMk_nhds continuousAt_id)

end

section

theorem controlled_sum {ι : Type*} [Fintype ι] {S : Set ℝ} {f : ι → ℝ → ℝ}
    (h : ∀ i, ControlledOn S (f i)) :
    ControlledOn S (fun x => ∑ i, f i x) := by
  unfold ControlledOn at h
  choose k hk using h
  refine ⟨∑ i, k i,Finset.sum_nonneg (fun i _ => (hk i).1),fun x hx y hy => ?_⟩
  simp only [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun i _ => (hk i).2 x hx y hy))

variable (M Y Z b a : ℝ) {l u : ℝ} {φ : Scalar}

theorem thermal_smooth (k : Slot) (z : ℝ × X) (hz : 1 < z.1) (c : Bool) :
    ContDiffAt ℝ 1 (fun p : ℝ × X =>
      (field M Y Z b a p.1).sumCurrent Bulk.Field.thermal c k p.2) z := by
  unfold Flow.sumCurrent
  refine ContDiffAt.sum fun i _ => ?_
  have h := Regular.fullMaterial M Y Z b a c i hz
  refine Fin.cases ?_ (fun j => ?_) k
  · exact ((h.density.mul contDiffAt_const).mul h.energy).add contDiffAt_const
  · exact ((h.density.mul (h.velocity j)).mul h.energy).add (h.flux j)

theorem drag_smooth (z : ℝ × X) (hz : 1 < z.1) (c : Bool) :
    ContDiffAt ℝ 1 (fun p : ℝ × X => (field M Y Z b a p.1).drag c p.2) z := by
  simp only [Flow.drag,dragAt,workAt]
  refine ContDiffAt.div_const (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ContDiffAt.sum fun r _ => ?_) _
  exact (((Regular.fullMaterial M Y Z b a c j hz).velocity r).sub
    ((Regular.fullMaterial M Y Z b a c i hz).velocity r)).mul
      (Regular.fullTransfer M Y Z b a c i j r hz)

theorem term (k : Slot) (hl : 1 < l) (t : Test univ φ) :
    ControlledOn (Icc l u) (fun x => (field M Y Z b a x).term φ k) :=
  controlled_neg (moving_body M (f := fun x c =>
    (field M Y Z b a x).sumCurrent Bulk.Field.thermal c k) hl (dx_cont t.smooth k)
      (t.compact.fderiv_apply ℝ (basis k)) (thermal_smooth M Y Z b a k))

theorem growth (hl : 1 < l) (t : Test univ φ) :
    ControlledOn (Icc l u) (fun x => (field M Y Z b a x).growth φ) :=
  term M Y Z b a 0 hl t

theorem outflow (hl : 1 < l) (t : Test univ φ) :
    ControlledOn (Icc l u) (fun x => (field M Y Z b a x).outflow φ) :=
  controlled_sum (f := fun j : Axis => fun x => (field M Y Z b a x).term φ j.succ)
    fun j => term M Y Z b a j.succ hl t

theorem drag (hl : 1 < l) (t : Test univ φ) :
    ControlledOn (Icc l u) (fun x =>
      (field M Y Z b a x).geo.body φ (field M Y Z b a x).drag) :=
  moving_body M (f := fun x => (field M Y Z b a x).drag) hl t.smooth.continuous
    t.compact (drag_smooth M Y Z b a)

end

section

/-- A laboratory test envelope.  The derivative bound controls translation
of the front and also the growth test. -/
structure Envelope (φ : Scalar) (B D : ℝ) : Prop where
  test : Test univ φ
  values : ∀ x, |φ x| ≤ B
  gradient : ∀ x, ‖fderiv ℝ φ x‖ ≤ D

variable {φ : Scalar} {B D : ℝ}

theorem envelope (t : Test univ φ) : ∃ B D, Envelope φ B D := by
  obtain ⟨B,hB⟩ := t.compact.exists_bound_of_continuous t.smooth.continuous
  obtain ⟨D,hD⟩ := (t.compact.fderiv ℝ).exists_bound_of_continuous
    (t.smooth.continuous_fderiv le_rfl)
  exact ⟨B,D,t,fun x => (Real.norm_eq_abs _).symm.trans_le (hB x),hD⟩

theorem value_nonneg (h : Envelope φ B D) : 0 ≤ B :=
  (abs_nonneg _).trans (h.values 0)

theorem derivative_nonneg (h : Envelope φ B D) : 0 ≤ D :=
  (norm_nonneg _).trans (h.gradient 0)

theorem translate (h : Envelope φ B D) (p q : X) : |φ p - φ q| ≤ D * dist p q := by
  rw [← Real.norm_eq_abs,dist_eq_norm]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => tdiff x) (fun x _ => h.gradient x) convex_univ (mem_univ q) (mem_univ p)
where
  tdiff := h.test.smooth.differentiable le_rfl

theorem derivative (h : Envelope φ B D) (i : Slot) (x : X) : |dx i φ x| ≤ D := by
  have hi : ‖basis i‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    by_cases hji : j = i
    · simp [basis,Pi.single_apply,hji]
    · simp [basis, Pi.single_apply,hji]
  rw [dx,← Real.norm_eq_abs]
  exact ((fderiv ℝ φ x).le_opNorm _).trans
    ((mul_le_mul (h.gradient x) hi (norm_nonneg _) (derivative_nonneg h)).trans_eq
      (mul_one _))

variable (M : ℝ) {l u x y : ℝ} {g : ℝ → Vec → ℝ}

/-- Only the propagation coordinate moves, by time times the Mach change. -/
theorem translation (hx : 1 < x) (hy : 1 < y) (p : Vec) :
    dist (point M x p) (point M y p) ≤ |p 0| * |x-y| := by
  refine (dist_pi_le_iff (by positivity : 0 ≤ |p 0| * |x-y|)).mpr fun i => ?_
  fin_cases i
  · exact (dist_self (p 0)).trans_le (by positivity)
  · change dist ((M-(wave x).Q) * p 0) ((M-(wave y).Q) * p 0) ≤ _
    rw [wave_Q hx,wave_Q hy,Real.dist_eq,← sub_mul,sub_sub_sub_cancel_left,
      abs_mul,abs_sub_comm,mul_comm]
  · exact (dist_self (p 1)).trans_le (by positivity)
  · exact (dist_self (p 2)).trans_le (by positivity)

theorem product_bound {a b c d L J m n : ℝ} (h₁ : |a-c| ≤ L) (h₂ : |b-d| ≤ J)
    (ha : |b| ≤ m) (hd : |c| ≤ n) :
    |a*b-c*d| ≤ L*m+n*J := by
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul h₁ ha (abs_nonneg _) ((abs_nonneg _).trans h₁))
    (mul_le_mul hd h₂ (abs_nonneg _) ((abs_nonneg _).trans hd))

def sheetRate (W : Set X) (B D L m : ℝ) :=
  L * B * volume.real (footprint W) + m * D * area W

theorem integrated_sheet_rate {L m : ℝ} (t : Envelope φ B D)
    (hl : 1 < l) (hL : 0 ≤ L) (hm : 0 ≤ m)
    (hg : ∀ x ∈ Icc l u, Continuous (sampled M φ g x))
    (hs : ∀ p ∈ footprint (tsupport φ), Varies (Icc l u) (fun x => g x p) L ∧
      ∀ x ∈ Icc l u, |g x p| ≤ m) :
    Varies (Icc l u) (fun x => (shape M x).sheet φ (g x))
      (sheetRate (tsupport φ) B D L m) := by
  have hw := compact_footprint t.test.compact
  have hD := derivative_nonneg t
  refine ⟨add_nonneg (mul_nonneg (mul_nonneg hL (value_nonneg t)) measureReal_nonneg)
    (mul_nonneg (mul_nonneg hm hD) (area_nonneg _)),fun x hx y hy => ?_⟩
  have hi (q : ℝ) (hq : q ∈ Icc l u) :=
    ContinuousOn.integrableOn_compact (μ := volume) hw (hg q hq).continuousOn
  have hc : IntegrableOn (fun _ => L * |x-y| * B) (footprint (tsupport φ)) volume :=
    continuousOn_const.integrableOn_compact hw
  have hwg : IntegrableOn (fun p : Vec => |p 0|) (footprint (tsupport φ)) volume :=
    (continuous_apply (0 : Axis)).abs.continuousOn.integrableOn_compact hw
  change |(shape M x).sheet φ (g x) - (shape M y).sheet φ (g y)| ≤ _
  rw [sheet_integral M x φ g,sheet_integral M y φ g,← integral_sub (hi x hx) (hi y hy),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae ((hi x hx).sub (hi y hy)).norm
      (hc.add'' (hwg.const_mul (m*D*|x-y|))) ?_).trans_eq ?_)
  · filter_upwards [ae_restrict_mem hw.measurableSet] with p hp
    simp only [Pi.add_apply,Pi.sub_apply,Real.norm_eq_abs]
    have hd := (translate t (point M x p) (point M y p)).trans
      (mul_le_mul_of_nonneg_left (translation M (hl.trans_le hx.1) (hl.trans_le hy.1) p) hD)
    refine (product_bound ((hs p hp).1.2 x hx y hy) hd (t.values _) ((hs p hp).2 y hy)).trans_eq ?_
    ring
  rw [integral_add hc (hwg.const_mul _),setIntegral_const,smul_eq_mul,integral_const_mul,
    sheetRate,area]
  ring

end

end Kasumi.Drive.Heating
end

#print axioms Kasumi.Drive.Heating.weighted
#print axioms Kasumi.Drive.Heating.area_nonneg
#print axioms Kasumi.Drive.Heating.area_finite
#print axioms Kasumi.Drive.Heating.linear_volume
#print axioms Kasumi.Drive.Heating.budget_one
#print axioms Kasumi.Drive.Heating.integral_difference
#print axioms Kasumi.Drive.Heating.pair_controls
#print axioms Kasumi.Drive.Heating.controls_weighted
#print axioms Kasumi.Drive.Heating.assemble_moment
#print axioms Kasumi.Drive.Heating.cell_measurable
#print axioms Kasumi.Drive.Heating.assemble_integral
#print axioms Kasumi.Drive.Heating.varies_constant
#print axioms Kasumi.Drive.Heating.varies_congr
#print axioms Kasumi.Drive.Heating.controlled_congr
#print axioms Kasumi.Drive.Heating.controlled_sub
#print axioms Kasumi.Drive.Heating.controlled_neg
#print axioms Kasumi.Drive.Heating.weighted_body
#print axioms Kasumi.Drive.Heating.density_continuous
#print axioms Kasumi.Drive.Heating.moving_body
#print axioms Kasumi.Drive.Heating.project
#print axioms Kasumi.Drive.Heating.point_smooth
#print axioms Kasumi.Drive.Heating.sheet_integral
#print axioms Kasumi.Drive.Heating.weighted_sheet
#print axioms Kasumi.Drive.Heating.moving_sheet
#print axioms Kasumi.Drive.Heating.controlled_sum
#print axioms Kasumi.Drive.Heating.thermal_smooth
#print axioms Kasumi.Drive.Heating.drag_smooth
#print axioms Kasumi.Drive.Heating.term
#print axioms Kasumi.Drive.Heating.growth
#print axioms Kasumi.Drive.Heating.outflow
#print axioms Kasumi.Drive.Heating.drag
#print axioms Kasumi.Drive.Heating.envelope
#print axioms Kasumi.Drive.Heating.value_nonneg
#print axioms Kasumi.Drive.Heating.derivative_nonneg
#print axioms Kasumi.Drive.Heating.translate
#print axioms Kasumi.Drive.Heating.derivative
#print axioms Kasumi.Drive.Heating.translation
#print axioms Kasumi.Drive.Heating.product_bound
#print axioms Kasumi.Drive.Heating.integrated_sheet_rate
