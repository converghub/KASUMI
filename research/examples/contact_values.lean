import GeneralCut
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.MeanValue

/-! WP 48. Transmission at contacts of finitely many space-time cells.

At a fixed point, label cells by equality of their field values there. The
first variation gives zero weak derivatives for the label function on a
neighbourhood. Its mollifications are constant on a common smaller ball.
Passing to the limit identifies every label seen on a set of positive
four-volume in that ball, including contacts of zero surface measure. -/
noncomputable section
namespace Kasumi.ContactValues
open Coupled General MeasureTheory Set Filter Metric
open scoped Topology Convolution

/-- Local vanishing of all weak derivatives. -/
def Flat (f : Scalar) (x : X) (r : ℝ) :=
  ∀ φ : Scalar, ContDiff ℝ 1 φ → HasCompactSupport φ → Function.support φ ⊆ ball x r →
    ∀ k : Slot, (∫ y, f y * dx k φ y) = 0

theorem basis_zero {D : X →L[ℝ] ℝ} (h : ∀ k, D (basis k) = 0) : D = 0 := by
  ext u
  have e : u = ∑ k, u k • basis k := by
    funext j
    simp [Finset.sum_apply,basis,Pi.single_apply]
  rw [e,map_sum]
  simp only [map_smul,h,smul_zero,Finset.sum_const_zero,ContinuousLinearMap.zero_apply]

variable {x z y : X} {r : ℝ} {f : Scalar}

theorem mirror (g : Scalar) (hs : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (hu : Function.support g ⊆ ball 0 (r/2)) (hz : z ∈ ball x (r/2)) :
    let a := fun y => -g (z-y)
    ContDiff ℝ 1 a ∧ HasCompactSupport a ∧ Function.support a ⊆ ball x r ∧
      ∀ k y, dx k a y = fderiv ℝ g (z-y) (basis k) := by
  refine ⟨(hs.comp (contDiff_const.sub contDiff_id)).neg,
    ?_,?_,?_⟩
  · have e : HasCompactSupport (fun y => (-1:ℝ) * (g ∘ Homeomorph.subLeft z) y) :=
      (hc.comp_homeomorph (Homeomorph.subLeft z)).mul_left
    simpa only [neg_one_mul] using e
  · intro y hy
    have d : z-y ∈ Function.support g := neg_ne_zero.mp hy
    have dy : dist y z < r/2 := by
      simpa only [mem_ball,dist_zero_right,← dist_eq_norm_sub,dist_comm z y] using hu d
    rw [mem_ball] at hz ⊢
    linarith only [dy,hz,dist_triangle y z x]
  intro k y
  have e := ((hs.differentiable le_rfl (z-y)).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub z)).neg
  change dx k (fun y => -(g ∘ HSub.hSub z) y) y = _
  rw [dx,e.fderiv]
  simp

theorem smoothed_flat (h : Flat f x r) (hf : LocallyIntegrable f volume)
    (g : Scalar) (hs : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (hu : Function.support g ⊆ ball 0 (r/2)) (hz : z ∈ ball x (r/2)) :
    HasFDerivAt (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) (0 : X →L[ℝ] ℝ) z := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have flip : (g ⋆[L,volume] f) = (f ⋆[L,volume] g) := by
    funext t
    rw [convolution_eq_swap,convolution_def]
    exact integral_congr_ae (Eventually.of_forall (fun t => mul_comm _ _))
  change HasFDerivAt (g ⋆[L,volume] f) _ z
  rw [flip]
  apply (hc.hasFDerivAt_convolution_right L hf hs z).congr_fderiv
  apply basis_zero
  intro k
  obtain ⟨a,b,c,d⟩ := mirror g hs hc hu hz
  rw [convolution_precompR_apply L hf (hc.fderiv ℝ) (hs.continuous_fderiv le_rfl),convolution_def]
  have e := h _ a b c k
  simp_rw [d] at e
  exact e

theorem smoothed_constant (h : Flat f x r) (hf : LocallyIntegrable f volume)
    (g : Scalar) (hs : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (hu : Function.support g ⊆ ball 0 (r/2)) (hy : y ∈ ball x (r/2))
    (hz : z ∈ ball x (r/2)) :
    (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y =
    (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) z := by
  have a := fun v (hv : v ∈ ball x (r/2)) => smoothed_flat h hf g hs hc hu hv
  exact (convex_ball x (r/2)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun v hv => (a v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => by rw [fderivWithin_of_isOpen isOpen_ball hv,(a v hv).fderiv]) hy hz


def tiny (n : ℕ) : ContDiffBump (0 : X) where
  rOut := 1 / ((n : ℝ) + 1)
  rIn := (1 / ((n : ℝ) + 1)) / 2
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

/-- Mollification followed by almost-everywhere convergence recovers a single local value.
The test uses no regularity of the support of `f`. -/
theorem constant_ae (h : Flat f x r) (hr : 0 < r) (hf : LocallyIntegrable f volume) :
    ∃ a : ℝ, ∀ᵐ y ∂volume, y ∈ ball x (r/2) → f y = a := by
  have hφ : Tendsto (fun i => (tiny i).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h'φ : ∀ᶠ i in atTop, (tiny i).rOut ≤ 2 * (tiny i).rIn := by
    refine Eventually.of_forall fun i => ?_
    simp only [tiny]
    linarith
  have q := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ h'φ hf
  have hB : ∃ᵐ z ∂volume, z ∈ ball x (r/2) :=
    frequently_ae_iff.mpr (isOpen_ball.measure_pos volume ⟨x,mem_ball_self (half_pos hr)⟩).ne'
  obtain ⟨z,hz,cz⟩ := (hB.and_eventually q).exists
  refine ⟨f z, ?_⟩
  filter_upwards [q] with y cy hy
  refine tendsto_nhds_unique (cy.congr' ?_) cz
  filter_upwards [hφ.eventually_lt_const (half_pos hr)] with n hn
  refine smoothed_constant h hf _ ?_ (tiny n).hasCompactSupport_normed ?_ hy hz
  · exact (tiny n).contDiff_normed (n := 1)
  · rw [(tiny n).support_normed_eq]
    exact ball_subset_ball hn.le


/-- Every neighbourhood meets the cell in positive four-volume. -/
def live (s : Set X) (x : X) := ∀ r : ℝ, 0 < r → 0 < volume (s ∩ ball x r)

variable {C E : Type*} [Fintype C] [MeasurableSpace E] {g : Geometry C E} {u : C → Scalar}

/-- A linear combination of cell indicators, using measurable hulls to respect the
set integrals even when an individual cell has no measurability hypothesis. -/
def mask (g : Geometry C E) (a : C → ℝ) (y : X) : ℝ :=
  ∑ i, (toMeasurable volume (g.cell i)).indicator (fun _ => a i) y

theorem mask_locallyIntegrable (g : Geometry C E) (a : C → ℝ) :
    LocallyIntegrable (mask g a) volume :=
  locallyIntegrable_finset_sum Finset.univ
    (f := fun i => (toMeasurable volume (g.cell i)).indicator (fun _ => a i))
    (fun i _ => (locallyIntegrable_const (a i)).indicator (measurableSet_toMeasurable _ _))

theorem mask_test (g : Geometry C E) (a : C → ℝ) {φ : Scalar}
    (hs : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (k : Slot) :
    (∫ y, mask g a y * dx k φ y) = ∑ i, ∫ y in g.cell i, dx k (fun t => a i * φ t) y := by
  have hd (i : C) (y : X) : dx k (fun t => a i * φ t) y = a i * dx k φ y := by
    rw [dx, fderiv_const_mul (hs.differentiable le_rfl y)]
    rfl
  have hi : Integrable (dx k φ) volume :=
    (dx_cont hs k).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ (basis k))
  let term (i : C) := (toMeasurable volume (g.cell i)).indicator (fun t => a i * dx k φ t)
  have ht (i : C) : Integrable (term i) volume :=
    (hi.const_mul (a i)).indicator (measurableSet_toMeasurable _ _)
  have eq (y : X) : mask g a y * dx k φ y = ∑ i, term i y := by
    rw [mask, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ =>
      (Set.indicator_mul_left _ (fun _ => a i) (dx k φ)).symm)
  simp_rw [eq, hd]
  rw [integral_finset_sum _ (fun i _ => ht i)]
  simp only [term, integral_indicator (measurableSet_toMeasurable _ _),
    Measure.restrict_toMeasurable_of_sFinite]


variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {w : C → X → Y}

/-- On a sufficiently small ball, interfaces can only identify labels that agree
at the contact point. Finiteness makes the ball independent of the pair. -/
theorem local_mask (v : Variation g) (hz : x ∈ interior g.zone)
    (hw : ∀ i, ContinuousAt (w i) x)
    (ht : ∀ᵐ s ∂g.surface, w (g.plus s) (g.point s) = w (g.minus s) (g.point s))
    (a : C → ℝ) (ha : ∀ i j, w i x = w j x → a i = a j) :
    ∃ r > 0, Flat (mask g a) x r := by
  have hn : ∀ᶠ y in 𝓝 x, ∀ i j, w i y = w j y → a i = a j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : w i x = w j x
    · exact Eventually.of_forall fun _ _ => ha i j e
    have hne : ∀ᶠ y in 𝓝 x, w i y ≠ w j y :=
      ((hw i).prodMk_nhds (hw j)) ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds e)
    filter_upwards [hne] with y hy e'
    exact (hy e').elim
  have hzone : ∀ᶠ y in 𝓝 x, y ∈ g.zone := mem_interior_iff_mem_nhds.mp hz
  obtain ⟨r,hr,hlocal⟩ := Metric.eventually_nhds_iff.mp (hn.and hzone)
  refine ⟨r/2, half_pos hr, ?_⟩
  intro φ hs hc hφ k
  have htest : Test g.zone φ := by
    refine ⟨hs, hc, ?_⟩
    intro y hy
    have hle := mem_closedBall.mp (closure_ball_subset_closedBall (closure_mono hφ hy))
    exact (hlocal (hle.trans_lt (half_lt_self hr))).2
  let F : C → Scalar := fun i y => a i * φ y
  have hF (i : C) : Test g.zone (F i) := htest.product contDiff_const
  have hzero : g.edge k F =ᵐ[g.surface] 0 := by
    filter_upwards [ht] with s heq
    by_cases e : φ (g.point s) = 0
    · simp [Geometry.edge, F, e]
    have hlt := (mem_ball.mp (hφ e)).trans (half_lt_self hr)
    have he := (hlocal hlt).1 (g.plus s) (g.minus s) heq
    simp [Geometry.edge, F, he]
  rw [mask_test g a hs hc k, v.gauss k F hF, integral_eq_zero_of_ae hzero, neg_zero]


/-- Measurable pieces of a cell see only its own label, even if the remaining
cells are merely sets used in the first-variation identity. -/
theorem mask_on (cover : ∀ᵐ y ∂volume, ∃! i, y ∈ g.cell i)
    (a : C → ℝ) {i : C} {s : Set X} (hs : MeasurableSet s) (hi : s ⊆ g.cell i) :
    ∀ᵐ y ∂volume, y ∈ s → mask g a y = a i := by
  have hu : ∀ᵐ y ∂volume, ∀ j, y ∈ s → y ∈ toMeasurable volume (g.cell j) → j = i := by
    refine ae_all_iff.mpr fun j => ?_
    by_cases e : j = i
    · exact Eventually.of_forall fun _ _ _ => e
    have hn : volume (g.cell j ∩ s) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp cover)
      intro y hy hcov
      exact e (hcov.unique hy.1 (hi hy.2))
    rw [← Measure.measure_toMeasurable_inter_of_sFinite hs] at hn
    refine ae_iff.mpr (measure_mono_null ?_ hn)
    intro y hy
    simp only [mem_setOf_eq, not_forall, exists_prop] at hy
    exact ⟨hy.2.1,hy.1⟩
  filter_upwards [hu] with y hy hys
  have hiy := subset_toMeasurable volume (g.cell i) (hi hys)
  rw [mask, Finset.sum_eq_single i, indicator_of_mem hiy]
  · intro j _ hji
    exact indicator_of_not_mem (fun hyj => hji (hy j hys hyj)) _
  · simp

theorem mask_value (cover : ∀ᵐ y ∂volume, ∃! i, y ∈ g.cell i)
    {a : C → ℝ} {t : ℝ} (h : ∀ᵐ y ∂volume, y ∈ ball x r → mask g a y = t)
    (hr : 0 < r) {i : C} {s : Set X} (hs : MeasurableSet s) (hi : s ⊆ g.cell i)
    (hx : live s x) : a i = t := by
  have he : ∃ᵐ y ∂volume, y ∈ s ∩ ball x r := frequently_ae_iff.mpr (hx r hr).ne'
  obtain ⟨y,⟨hy,hb⟩,hv,hm⟩ := (he.and_eventually (h.and (mask_on cover a hs hi))).exists
  exact (hm hy).symm.trans (hv hb)


/-- Pointwise transmission at any interior point supported by measurable pieces
of two cells. Only continuity at this point is required, and the transmitted
field may take values in any Hausdorff space. -/
theorem glue_local (v : Variation g) (hz : x ∈ interior g.zone)
    (cover : ∀ᵐ y ∂volume, ∃! i, y ∈ g.cell i)
    (hw : ∀ i, ContinuousAt (w i) x)
    (ht : ∀ᵐ s ∂g.surface, w (g.plus s) (g.point s) = w (g.minus s) (g.point s))
    {c d : C} {s t : Set X} (hs : MeasurableSet s) (ht' : MeasurableSet t)
    (hsc : s ⊆ g.cell c) (htd : t ⊆ g.cell d) (hc : live s x) (hd : live t x) :
    w c x = w d x := by
  classical
  let a (i : C) : ℝ := if w i x = w c x then 1 else 0
  have ha (i j : C) (e : w i x = w j x) : a i = a j := by simp only [a,e]
  obtain ⟨r,hr,h⟩ := local_mask v hz hw ht a ha
  obtain ⟨b,hb⟩ := constant_ae h hr (mask_locallyIntegrable g a)
  have hcd : a c = a d :=
    (mask_value cover hb (half_pos hr) hs hsc hc).trans
      (mask_value cover hb (half_pos hr) ht' htd hd).symm
  by_contra hne
  simp [a, Ne.symm hne] at hcd

/-- The support formulation applies even to measurable cells of empty interior. -/
theorem glue_support (v : Variation g) (hz : g.zone = univ)
    (cover : ∀ᵐ x ∂volume, ∃! c, x ∈ g.cell c) (hm : ∀ i, MeasurableSet (g.cell i))
    (hu : ∀ c, Continuous (u c))
    (ht : ∀ᵐ y ∂g.surface, u (g.plus y) (g.point y) = u (g.minus y) (g.point y))
    {c d : C} {x : X} (hc : live (g.cell c) x) (hd : live (g.cell d) x) :
    u c x = u d x :=
  glue_local v (by simp [hz]) cover (fun i => (hu i).continuousAt) ht
    (hm c) (hm d) (Subset.refl _) (Subset.refl _) hc hd

theorem live_interior {s : Set X} (hx : x ∈ closure (interior s)) :
    live (interior s) x := by
  intro r hr
  obtain ⟨y,hy,hdy⟩ := Metric.mem_closure_iff.mp hx r hr
  exact (isOpen_interior.inter isOpen_ball).measure_pos volume ⟨y,hy,mem_ball'.mpr hdy⟩

/-- For closures of interiors no measurability of the cells is needed. -/
theorem glue (v : Variation g) (hz : g.zone = univ)
    (cover : ∀ᵐ x ∂volume, ∃! c, x ∈ g.cell c) (hu : ∀ c, Continuous (u c))
    (ht : ∀ᵐ y ∂g.surface, u (g.plus y) (g.point y) = u (g.minus y) (g.point y))
    {c d : C} {x : X} (hc : x ∈ closure (interior (g.cell c)))
    (hd : x ∈ closure (interior (g.cell d))) : u c x = u d x :=
  glue_local v (by simp [hz]) cover (fun i => (hu i).continuousAt) ht
    isOpen_interior.measurableSet isOpen_interior.measurableSet interior_subset interior_subset
    (live_interior hc) (live_interior hd)

end Kasumi.ContactValues

#print axioms Kasumi.ContactValues.basis_zero
#print axioms Kasumi.ContactValues.mirror
#print axioms Kasumi.ContactValues.smoothed_flat
#print axioms Kasumi.ContactValues.smoothed_constant
#print axioms Kasumi.ContactValues.constant_ae
#print axioms Kasumi.ContactValues.mask_locallyIntegrable
#print axioms Kasumi.ContactValues.mask_test
#print axioms Kasumi.ContactValues.local_mask
#print axioms Kasumi.ContactValues.mask_on
#print axioms Kasumi.ContactValues.mask_value
#print axioms Kasumi.ContactValues.glue_local
#print axioms Kasumi.ContactValues.glue_support
#print axioms Kasumi.ContactValues.live_interior
#print axioms Kasumi.ContactValues.glue
