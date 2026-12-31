import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import ignition

/-!
Whole-space weak transport in the affine shear, with continuous data.
The equivalence with characteristic transport does not require transverse
derivatives. For prescribed sources it yields a Cauchy problem with a
sharp pointwise residual certificate.
-/
noncomputable section

namespace Kasumi.Selection
open Set General Coupled MeasureTheory Filter
open scoped Topology

/-- Whole-space transport tested against compactly supported C¹ functions. -/
def WeakTransport (b U : ℝ) (f J : Scalar) : Prop :=
  ∀ φ : Scalar, Test univ φ →
    ∫ x, (f x * Carrier.rate b U φ x + J x * φ x) = 0

/-- The shear flow parametrised by elapsed time. -/
def shear (b U t : ℝ) (x : X) : X := x + t • Trigger.tangent b U x

theorem shear_zero (b U : ℝ) (x : X) : shear b U 0 x = x := by simp [shear]

theorem shear_add (b U s t : ℝ) (x : X) :
    shear b U s (shear b U t x) = shear b U (t+s) x := by
  have h : shear b U t x 2 = x 2 := by
    simp +decide [shear, Trigger.tangent, basis, Pi.single_apply]
  have ha : Trigger.tangent b U (shear b U t x) = Trigger.tangent b U x := by
    simp only [Trigger.tangent, h]
  change shear b U t x + s • Trigger.tangent b U (shear b U t x) = _
  rw [ha]
  simp only [shear, add_smul, add_assoc]

theorem shear_cont (b U : ℝ) : Continuous (Function.uncurry (shear b U)) :=
  continuous_snd.add (continuous_fst.smul
    (continuous_const.add ((continuous_const.add
      (continuous_const.mul ((continuous_apply 2).comp continuous_snd))).smul continuous_const)))

theorem shear_smooth (b U t : ℝ) : ContDiff ℝ 1 (shear b U t) :=
  contDiff_id.add (contDiff_const.smul
    (contDiff_const.add ((contDiff_const.add
      (contDiff_const.mul (contDiff_apply ℝ ℝ 2))).smul contDiff_const)))

def shearMap (b U t : ℝ) : X ≃ₜ X where
  toFun := shear b U t
  invFun := shear b U (-t)
  left_inv x := by rw [shear_add, add_neg_cancel, shear_zero]
  right_inv x := by rw [shear_add, neg_add_cancel, shear_zero]
  continuous_toFun := (shear_smooth b U t).continuous
  continuous_invFun := (shear_smooth b U (-t)).continuous

/-- Disintegrate along the invariant transverse coordinate. On each fibre
the motion is a translation, including the clock coordinate. -/
theorem shear_volume (b U t : ℝ) : MeasurePreserving (shear b U t) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (3+1) => ℝ) 2
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
  let a : ℝ → Fin 3 → ℝ := fun r j =>
    (basis 0 + (U+b*r) • basis 1) (Fin.succAbove (2 : Slot) j)
  let g : ℝ × (Fin 3 → ℝ) → ℝ × (Fin 3 → ℝ) := fun z => (z.1, z.2 + t • a z.1)
  have hg : MeasurePreserving g := by
    refine (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun r y => y + t • a r) ?_ ?_
    · have ha : Continuous a := by
        apply continuous_pi
        intro j
        simp only [a, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact continuous_const.add ((continuous_const.add
          (continuous_const.mul continuous_id')).mul continuous_const)
      exact (continuous_snd.add (continuous_const.smul (ha.comp continuous_fst))).measurable
    exact Eventually.of_forall fun r =>
      (measurePreserving_add_right volume (t • a r)).map_eq
  have eq : shear b U t = e.symm ∘ g ∘ e := by
    funext p
    apply e.injective
    rw [Function.comp_apply, e.apply_symm_apply]
    apply Prod.ext
    · change shear b U t p 2 = p 2
      simp +decide [shear, Trigger.tangent, basis, Pi.single_apply]
    · funext j
      rfl
  rw [eq]
  exact (he.symm e).comp (hg.comp he)

theorem shear_integral (b U t : ℝ) (f : Scalar) :
    ∫ x, f (shear b U t x) = ∫ x, f x :=
  (shear_volume b U t).integral_comp (shearMap b U t).measurableEmbedding f

theorem shear_test (b U t : ℝ) {φ : Scalar} (hφ : Test univ φ) :
    Test univ (φ ∘ shear b U t) :=
  ⟨hφ.smooth.comp (shear_smooth b U t), hφ.compact.comp_homeomorph (shearMap b U t),
    subset_univ _⟩

theorem shear_deriv (b U : ℝ) {f J : Scalar}
    (hd : ∀ x t, HasDerivAt (fun s => f (Ignition.line b U x s))
      (J (Ignition.line b U x t)) t) (x : X) (t : ℝ) :
    HasDerivAt (fun s => f (shear b U s x)) (J (shear b U t x)) t := by
  have h := (hd x (t + x 0)).comp t ((hasDerivAt_id' t).add_const (x 0))
  simpa only [Function.comp_def, Ignition.line, add_sub_cancel_right, mul_one, shear] using h

theorem shear_rate (b U t : ℝ) {φ : Scalar} (hφ : Test univ φ) (x : X) :
    Carrier.rate b U (φ ∘ shear b U t) x = Carrier.rate b U φ (shear b U t x) := by
  have h := shear_deriv b U (Ignition.along_line b U (shear_test b U t hφ).smooth) x 0
  have h' := (shear_deriv b U (Ignition.along_line b U hφ.smooth) x (0+t)).comp 0
    ((hasDerivAt_id' (0:ℝ)).add_const t)
  simp only [Function.comp_def, shear_add, shear_zero] at h
  simp only [Function.comp_def, zero_add, mul_one] at h'
  exact h.unique h'

theorem rate_support (b U : ℝ) {φ : Scalar} (hφ : Test univ φ) :
    HasCompactSupport (Carrier.rate b U φ) := by
  change HasCompactSupport (dx 0 φ + (fun x : X => U + b * x 2) * dx 1 φ)
  exact (hφ.compact.fderiv_apply ℝ (basis 0)).add
    (hφ.compact.fderiv_apply ℝ (basis 1)).mul_left

theorem pairing_integrable {A B : Scalar} (hA : Continuous A) (hB : Continuous B)
    (kB : HasCompactSupport B) : Integrable (fun x => A x * B x) :=
  (hA.mul hB).integrable_of_hasCompactSupport (kB.mul_left (f := A))

/-- Differentiation of the pairing is local in elapsed time. Pulling the
support of the derivative back over a compact time interval supplies a
single compact spatial bound. Neither factor needs a transverse derivative. -/
theorem shear_pairing_deriv (b U : ℝ) {A B C : Scalar}
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C)
    (kB : HasCompactSupport B) (kC : HasCompactSupport C)
    (hd : ∀ x t, HasDerivAt (fun s => B (shear b U s x)) (C (shear b U t x)) t)
    (t : ℝ) :
    HasDerivAt (fun s => ∫ x, A x * B (shear b U s x)) (∫ x, A x * C (shear b U t x)) t := by
  let K := (fun p : ℝ × X => shear b U (-p.1) p.2) ''
    (Metric.closedBall t 1 ×ˢ tsupport C)
  have hk : IsCompact K := ((isCompact_closedBall t 1).prod kC).image
    ((shear_cont b U).comp (continuous_fst.neg.prodMk continuous_snd))
  have hD : Continuous (fun p : ℝ × X => A p.2 * C (shear b U p.1 p.2)) :=
    (hA.comp continuous_snd).mul (hC.comp (shear_cont b U))
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t 1).prod hk).exists_bound_of_continuousOn
    hD.continuousOn
  let bound := K.indicator (fun _ => M)
  have k : Integrable bound :=
    (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const.mpr (.inr hk.measure_lt_top))
  have e (s : ℝ) : Continuous (shear b U s) := (shear_smooth b U s).continuous
  have hm (s : ℝ) : Continuous (fun x => A x * B (shear b U s x)) := hA.mul (hB.comp (e s))
  have hi : Integrable (fun x => A x * B (shear b U t x)) :=
    pairing_integrable hA (hB.comp (e t)) (kB.comp_homeomorph (shearMap b U t))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => A x * B (shear b U s x)) (F' := fun s x => A x * C (shear b U s x))
    (x₀ := t) (ε := 1) one_pos (Eventually.of_forall fun s => (hm s).aestronglyMeasurable)
    hi (hA.mul (hC.comp (e t))).aestronglyMeasurable ?_ k ?_).2
  · refine Eventually.of_forall fun x s hs => ?_
    have hs' := Metric.ball_subset_closedBall hs
    by_cases hx : x ∈ K
    · rw [show bound x = M from indicator_of_mem hx _]
      exact hM (s,x) ⟨hs',hx⟩
    have hz : C (shear b U s x) = 0 := by
      by_contra hn
      exact hx ⟨(s,shear b U s x), ⟨hs', subset_tsupport C hn⟩,
        by simp only [shear_add, add_neg_cancel, shear_zero]⟩
    simp [hz, bound, hx]
  · exact Eventually.of_forall fun x s _ => (hd x s).const_mul (A x)

/-- The integral of a compactly supported along-flow derivative vanishes. -/
theorem shear_integral_rate (b U : ℝ) {B C : Scalar}
    (hB : Continuous B) (hC : Continuous C)
    (kB : HasCompactSupport B) (kC : HasCompactSupport C)
    (hd : ∀ x t, HasDerivAt (fun s => B (Ignition.line b U x s))
      (C (Ignition.line b U x t)) t) : ∫ x, C x = 0 := by
  have h := shear_pairing_deriv b U (A := fun _ => 1) continuous_const hB hC kB kC
    (shear_deriv b U hd) 0
  simp only [one_mul, shear_integral] at h
  exact h.unique (hasDerivAt_const (0:ℝ) (∫ x, B x))

theorem weak_of_along (b U : ℝ) {f J : Scalar} (hf : Continuous f) (hJ : Continuous J)
    (hd : ∀ x t, HasDerivAt (fun s => f (Ignition.line b U x s))
      (J (Ignition.line b U x t)) t) : WeakTransport b U f J := by
  intro φ hφ
  refine shear_integral_rate b U (B := f * φ) (C := f * Carrier.rate b U φ + J * φ)
    (hf.mul hφ.smooth.continuous)
    ((hf.mul (Carrier.rate_cont b U hφ.smooth)).add (hJ.mul hφ.smooth.continuous))
    hφ.compact.mul_left
    ((rate_support b U hφ).mul_left.add hφ.compact.mul_left) ?_
  intro x t
  simpa only [Pi.mul_apply, Pi.add_apply, add_comm] using
    (hd x t).mul (Ignition.along_line b U hφ.smooth x t)

/-- Subtract solutions with the same continuous forcing. -/
theorem weak_sub_same (b U : ℝ) {f g J : Scalar}
    (hf : Continuous f) (hg : Continuous g) (hJ : Continuous J)
    (wf : WeakTransport b U f J) (wg : WeakTransport b U g J) :
    WeakTransport b U (f - g) 0 := by
  intro φ hφ
  have hi := pairing_integrable hJ hφ.smooth.continuous hφ.compact
  have ih := pairing_integrable hf (Carrier.rate_cont b U hφ.smooth) (rate_support b U hφ)
  have ik := pairing_integrable hg (Carrier.rate_cont b U hφ.smooth) (rate_support b U hφ)
  have a := wf φ hφ
  have c := wg φ hφ
  rw [integral_add ih hi] at a
  rw [integral_add ik hi] at c
  simp only [Pi.sub_apply, Pi.zero_apply, zero_mul, add_zero, sub_mul, integral_sub ih ik]
  exact sub_eq_zero.mpr (add_right_cancel (a.trans c.symm))

theorem homogeneous_pairing (b U : ℝ) {f φ : Scalar} (hf : Continuous f)
    (hw : WeakTransport b U f 0) (hφ : Test univ φ) (t : ℝ) :
    ∫ x, f x * φ (shear b U t x) = ∫ x, f x * φ x := by
  let q := fun s => ∫ x, f x * φ (shear b U s x)
  have hd (s : ℝ) : HasDerivAt q 0 s := by
    have h := shear_pairing_deriv b U hf hφ.smooth.continuous (Carrier.rate_cont b U hφ.smooth)
      hφ.compact (rate_support b U hφ) (shear_deriv b U (Ignition.along_line b U hφ.smooth)) s
    have hz := hw _ (shear_test b U s hφ)
    simp only [Pi.zero_apply, zero_mul, add_zero, shear_rate b U s hφ] at hz
    exact h.congr_deriv hz
  have hc := is_const_of_deriv_eq_zero (f := q) (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [q, shear_zero] using hc

/-- Distributional invariance implies pointwise invariance for a continuous
representative. The test functions used to separate representatives can be smooth. -/
theorem homogeneous_shear (b U : ℝ) {f : Scalar} (hf : Continuous f)
    (hw : WeakTransport b U f 0) (t : ℝ) :
    f ∘ shear b U t = f := by
  have hft := hf.comp (shear_smooth b U t).continuous
  apply (Continuous.ae_eq_iff_eq volume hft hf).mp
  refine ae_eq_of_integral_contDiff_smul_eq hft.locallyIntegrable hf.locallyIntegrable ?_
  intro φ hφ hK
  have test : Test univ φ := ⟨contDiff_infty.mp hφ 1, hK, subset_univ _⟩
  have e := (shear_integral b U t (fun x => f x * φ (shear b U (-t) x))).trans
    (homogeneous_pairing b U hf hw test (-t))
  simpa only [Function.comp_apply, smul_eq_mul, shear_add, add_neg_cancel, shear_zero, mul_comm]
    using e

/-- Integrated source on the complete line, from the initial time. -/
def sourcePrimitive (b U : ℝ) (J : Scalar) (x : X) : ℝ :=
  ∫ s in (0:ℝ)..x 0, J (Ignition.line b U x s)

theorem line_cont (b U : ℝ) : Continuous (Function.uncurry (Ignition.line b U)) := by
  have h : Continuous (fun p : X × ℝ => (p.2 - p.1 0, p.1)) :=
    (continuous_snd.sub ((continuous_apply 0).comp continuous_fst)).prodMk continuous_fst
  exact (shear_cont b U).comp h

theorem line_repeat (b U : ℝ) (x : X) (s t : ℝ) :
    Ignition.line b U (Ignition.line b U x s) t = Ignition.line b U x t := by
  change shear b U (t - Ignition.line b U x s 0) (Ignition.line b U x s) = _
  rw [Ignition.clock]
  change shear b U (t-s) (shear b U (s-x 0) x) = shear b U (t-x 0) x
  rw [shear_add, show s-x 0+(t-s) = t-x 0 by ring]

theorem sourcePrimitive_cont (b U : ℝ) {J : Scalar} (hJ : Continuous J) :
    Continuous (sourcePrimitive b U J) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun x s => J (Ignition.line b U x s)) (hJ.comp (line_cont b U)) (continuous_apply 0)

theorem sourcePrimitive_line (b U : ℝ) (J : Scalar) (x : X) (t : ℝ) :
    sourcePrimitive b U J (Ignition.line b U x t) =
      ∫ s in (0:ℝ)..t, J (Ignition.line b U x s) := by
  simp only [sourcePrimitive, Ignition.clock, line_repeat]

theorem sourcePrimitive_deriv (b U : ℝ) {J : Scalar} (hJ : Continuous J) (x : X) (t : ℝ) :
    HasDerivAt (fun s => sourcePrimitive b U J (Ignition.line b U x s))
      (J (Ignition.line b U x t)) t := by
  have hc : Continuous (fun s => J (Ignition.line b U x s)) :=
    (hJ.comp (line_cont b U)).comp (continuous_const.prodMk continuous_id')
  simp only [sourcePrimitive_line]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- Pointwise representation, valid for either sign of the elapsed time. -/
theorem weak_representation (b U : ℝ) {f J : Scalar} (hf : Continuous f) (hJ : Continuous J)
    (hw : WeakTransport b U f J) (x : X) (t : ℝ) :
    f (Ignition.line b U x t) = f (Ignition.line b U x 0) +
      ∫ s in (0:ℝ)..t, J (Ignition.line b U x s) := by
  have hp := sourcePrimitive_cont b U hJ
  have wp := weak_of_along b U hp hJ (sourcePrimitive_deriv b U hJ)
  have hg := homogeneous_shear b U (hf.sub hp) (weak_sub_same b U hf hp hJ hw wp)
  have h (s : ℝ) : f (Ignition.line b U x s) - sourcePrimitive b U J (Ignition.line b U x s) =
      f x - sourcePrimitive b U J x := congrFun (hg (s-x 0)) x
  have he := (h t).trans (h 0).symm
  simp only [sourcePrimitive_line, intervalIntegral.integral_same, sub_zero] at he
  exact sub_eq_iff_eq_add.mp he

/-- Continuous weak solutions have a classical derivative on every shear line.
No regularity of transverse derivatives of the state or source is assumed. -/
theorem transport_iff (b U : ℝ) {f J : Scalar} (hf : Continuous f) (hJ : Continuous J) :
    WeakTransport b U f J ↔ ∀ x t, HasDerivAt (fun s => f (Ignition.line b U x s))
      (J (Ignition.line b U x t)) t := by
  refine ⟨?_, weak_of_along b U hf hJ⟩
  intro hw x t
  have hd := (sourcePrimitive_deriv b U hJ x t).const_add (f (Ignition.line b U x 0))
  simp only [sourcePrimitive_line] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall (weak_representation b U hf hJ hw x))

/-- A solution with prescribed (state-independent) source and trace.
At time zero the three entries of the label are x₁, x₂, x₃. -/
def prescribedTransport (b U : ℝ) (u : Vec → ℝ) (J : Scalar) (x : X) : ℝ :=
  u (Trigger.label b U 0 x) + sourcePrimitive b U J x

def TransportIVP (b U : ℝ) (u : Vec → ℝ) (J f : Scalar) : Prop :=
  Continuous f ∧ WeakTransport b U f J ∧
    ∀ x : X, x 0 = 0 → f x = u ![x 1, x 2, x 3]

theorem prescribed_solves (b U : ℝ) {u : Vec → ℝ} {J : Scalar}
    (hu : Continuous u) (hJ : Continuous J) :
    TransportIVP b U u J (prescribedTransport b U u J) := by
  have hc : Continuous (prescribedTransport b U u J) :=
    (hu.comp (Trigger.label_c1 b U 0).continuous).add (sourcePrimitive_cont b U hJ)
  refine ⟨hc, weak_of_along b U hc hJ ?_, ?_⟩
  · intro x t
    simp only [prescribedTransport, Ignition.keep]
    exact (sourcePrimitive_deriv b U hJ x t).const_add _
  · intro x hx
    simp [prescribedTransport, Trigger.label, sourcePrimitive, hx]

theorem weak_trace_formula (b U : ℝ) {u : Vec → ℝ} {J f : Scalar} (hJ : Continuous J)
    (hf : TransportIVP b U u J f) :
    f = prescribedTransport b U u J := by
  funext x
  have h := weak_representation b U hf.1 hJ hf.2.1 x (x 0)
  rw [Ignition.here, hf.2.2 _ (Ignition.clock b U x 0)] at h
  have he : ![Ignition.line b U x 0 1, Ignition.line b U x 0 2, Ignition.line b U x 0 3] =
      Trigger.label b U 0 x := by
    rw [← Ignition.keep b U 0 x 0]
    simp [Trigger.label, Ignition.clock]
  rw [he] at h
  exact h

theorem transport_existsUnique (b U : ℝ) {u : Vec → ℝ} {J : Scalar}
    (hu : Continuous u) (hJ : Continuous J) :
    ∃! f : Scalar, TransportIVP b U u J f :=
  ⟨_, prescribed_solves b U hu hJ, fun _ hf => weak_trace_formula b U hJ hf⟩

/-- Exact error for a continuous reconstruction whose weak residual is R. -/
theorem transport_residual_identity (b U : ℝ) (u : Vec → ℝ) {J R a : Scalar}
    (hJ : Continuous J) (hR : Continuous R) (ha : Continuous a)
    (hw : WeakTransport b U a (J + R)) (x : X) :
    a x - prescribedTransport b U u J x =
      a (Ignition.line b U x 0) - u (Trigger.label b U 0 x) + sourcePrimitive b U R x := by
  have h := weak_representation b U ha (hJ.add hR) hw x (x 0)
  have hc (F : Scalar) (hF : Continuous F) :
      IntervalIntegrable (fun t => F (Ignition.line b U x t)) volume 0 (x 0) :=
    ((hF.comp (line_cont b U)).comp (continuous_const.prodMk continuous_id')).intervalIntegrable _ _
  simp only [Ignition.here, Pi.add_apply, intervalIntegral.integral_add (hc J hJ) (hc R hR)] at h
  rw [h]
  unfold prescribedTransport sourcePrimitive
  ring

/-- A local certificate needs only the initial error at one foot point
and the residual on the corresponding characteristic segment. -/
theorem transport_residual_bound (b U : ℝ) (u : Vec → ℝ) {J R a : Scalar} {d η : ℝ}
    (hJ : Continuous J) (hR : Continuous R) (ha : Continuous a)
    (hw : WeakTransport b U a (J + R)) (x : X)
    (h₀ : |a (Ignition.line b U x 0) - u (Trigger.label b U 0 x)| ≤ d)
    (hr : ∀ t ∈ uIcc (0:ℝ) (x 0), |R (Ignition.line b U x t)| ≤ η) :
    |a x - prescribedTransport b U u J x| ≤ d + η * |x 0| := by
  rw [transport_residual_identity b U u hJ hR ha hw]
  refine (abs_add_le _ _).trans (add_le_add h₀ ?_)
  have e := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s => R (Ignition.line b U x s)) (a := 0) (b := x 0) (C := η)
    (fun t ht => by simpa only [Real.norm_eq_abs] using hr t (uIoc_subset_uIcc ht))
  simpa only [sourcePrimitive, Real.norm_eq_abs, sub_zero] using e

/-- Uniform initial and residual bounds give a pointwise estimate everywhere.
The hypotheses involve only the data and the continuous reconstruction. -/
theorem transport_certificate (b U : ℝ) {u : Vec → ℝ} {J R a : Scalar} {d η : ℝ}
    (hu : Continuous u) (hJ : Continuous J) (hR : Continuous R) (ha : Continuous a)
    (hw : WeakTransport b U a (J + R))
    (h₀ : ∀ x : X, x 0 = 0 → |a x - u ![x 1, x 2, x 3]| ≤ d)
    (hr : ∀ x, |R x| ≤ η) :
    (∃! f : Scalar, TransportIVP b U u J f) ∧
      ∀ f, TransportIVP b U u J f → ∀ x, |a x - f x| ≤ d + η * |x 0| := by
  refine ⟨transport_existsUnique b U hu hJ, ?_⟩
  intro f hf x
  rw [weak_trace_formula b U hJ hf]
  refine transport_residual_bound b U u hJ hR ha hw x ?_ (fun t _ => hr _)
  rw [← Ignition.keep b U 0 x 0]
  simpa only [Trigger.label, Ignition.clock, mul_zero, sub_zero, add_zero] using
    h₀ _ (Ignition.clock b U x 0)

/-- Every point attains the bound for suitable constant initial and source
perturbations of the zero solution. -/
theorem transport_sharp (b U : ℝ) {d η : ℝ} (hd : 0 ≤ d) (hη : 0 ≤ η) (x : X) :
    ∃ a R : Scalar, Continuous a ∧ Continuous R ∧ WeakTransport b U a R ∧
      (∀ z : X, z 0 = 0 → |a z| = d) ∧ (∀ z, |R z| = η) ∧ |a x| = d + η * |x 0| := by
  let r := if 0 ≤ x 0 then η else -η
  have hr : |r| = η := by
    unfold r
    split <;> simp [abs_of_nonneg hη]
  have hx : x 0 * r = η * |x 0| := by
    unfold r
    split
    · next h => rw [abs_of_nonneg h, mul_comm]
    · next h => rw [abs_of_neg (lt_of_not_ge h), mul_neg, mul_neg, mul_comm]
  have hc := prescribed_solves b U (u := fun _ => d) (J := fun _ => r)
    continuous_const continuous_const
  refine ⟨_, _, hc.1, continuous_const, hc.2.1, fun z hz => ?_, fun _ => hr, ?_⟩
  · rw [hc.2.2 z hz, abs_of_nonneg hd]
  · simp only [prescribedTransport, sourcePrimitive, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, hx]
    exact abs_of_nonneg (add_nonneg hd (mul_nonneg hη (abs_nonneg _)))

end Kasumi.Selection
end

#print axioms Kasumi.Selection.shear_zero
#print axioms Kasumi.Selection.shear_add
#print axioms Kasumi.Selection.shear_cont
#print axioms Kasumi.Selection.shear_smooth
#print axioms Kasumi.Selection.shear_volume
#print axioms Kasumi.Selection.shear_integral
#print axioms Kasumi.Selection.shear_test
#print axioms Kasumi.Selection.shear_deriv
#print axioms Kasumi.Selection.shear_rate
#print axioms Kasumi.Selection.rate_support
#print axioms Kasumi.Selection.pairing_integrable
#print axioms Kasumi.Selection.shear_pairing_deriv
#print axioms Kasumi.Selection.shear_integral_rate
#print axioms Kasumi.Selection.weak_of_along
#print axioms Kasumi.Selection.weak_sub_same
#print axioms Kasumi.Selection.homogeneous_pairing
#print axioms Kasumi.Selection.homogeneous_shear
#print axioms Kasumi.Selection.line_cont
#print axioms Kasumi.Selection.line_repeat
#print axioms Kasumi.Selection.sourcePrimitive_cont
#print axioms Kasumi.Selection.sourcePrimitive_line
#print axioms Kasumi.Selection.sourcePrimitive_deriv
#print axioms Kasumi.Selection.weak_representation
#print axioms Kasumi.Selection.transport_iff
#print axioms Kasumi.Selection.prescribed_solves
#print axioms Kasumi.Selection.weak_trace_formula
#print axioms Kasumi.Selection.transport_existsUnique
#print axioms Kasumi.Selection.transport_residual_identity
#print axioms Kasumi.Selection.transport_residual_bound
#print axioms Kasumi.Selection.transport_certificate
#print axioms Kasumi.Selection.transport_sharp
