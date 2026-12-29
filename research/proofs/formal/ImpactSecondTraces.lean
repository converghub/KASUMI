import ImpactSecondPositive

noncomputable section
namespace Kasumi.Impact.Film.Second
open Coupled Wedge MeasureTheory

/-! Positivity on shock faces does not require extending the transverse
liquid profile beyond the strip. These estimates distinguish strict
reflected shocks from matching and expanding waves. -/

variable {S : Stack} (w : Window S) (b : Bool) (φ : Bool → Scalar)

theorem scaled_positive (a e : ℝ) (m : Line) {ψ : Scalar} (hp : Continuous ψ)
    (hψ : ∀ z, 0 ≤ ψ z) (h : 0 < span a e m ψ) :
    0 < span a e m (scaled b ψ) := by
  have hm : MeasurableSet (footprint a e) := measurableSet_Icc
  have hf (p : Vec) (h : p ∈ footprint a e) : 0 < factor b (location m p) :=
    factor_pos _ _ ((footprint_iff p).mp h).2.1
  have hs : IntegrableOn (fun p => scaled b ψ (location m p)) (footprint a e) volume := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    intro p h
    exact ((hp.comp (location_cont m)).continuousAt.div
      ((factor_smooth b).continuous.comp (location_cont m)).continuousAt
      (hf p h).ne').continuousWithinAt
  have hn : 0 ≤ᵐ[volume.restrict (footprint a e)] fun p => scaled b ψ (location m p) := by
    filter_upwards [ae_restrict_mem hm] with p h
    exact div_nonneg (hψ _) (hf p h).le
  apply (integral_pos_iff_support_of_nonneg_ae hn hs).mpr
  have ht := (integral_pos_iff_support_of_nonneg (fun _ => hψ _)
    (hp.comp (location_cont m)).integrableOn_Icc).mp h
  change 0 < volume.restrict (footprint a e) (Function.support (fun p => ψ (location m p))) at ht
  rw [Measure.restrict_apply' hm] at ht ⊢
  apply ht.trans_le
  apply measure_mono
  intro p h
  exact ⟨div_ne_zero h.1 (hf p h.2).ne',h.2⟩

theorem span_detects (a e : ℝ) (m : Line)
    (hp : Continuous (φ b)) (hφ : ∀ z, 0 ≤ φ b z) (hd : Detects w φ)
    (h : 0 < span a e m w.probe) : 0 < span a e m (φ b) := by
  have ht := (integral_pos_iff_support_of_nonneg (fun _ => w.probe_nonneg _)
    (w.probe_smooth.continuous.comp (location_cont m)).integrableOn_Icc).mp h
  apply (integral_pos_iff_support_of_nonneg (fun _ => hφ _)
    (hp.comp (location_cont m)).integrableOn_Icc).mpr
  apply ht.trans_le
  apply measure_mono
  intro p h
  exact (hd.interior b _ ((w.probe_pos _).mp (lt_of_le_of_ne (w.probe_nonneg _) (Ne.symm h)))).ne'

theorem incident_strict (hp : Continuous (φ b)) (hφ : ∀ z, 0 ≤ φ b z)
    (hd : Detects w φ) :
    0 < span w.start 0 (path 0 0 S.gas.s) (φ b) * S.gas.a.production S.gas.d ∧
    0 < advanceShock b S (φ b) := by
  have hg := S.gas.a.production_pos S.gas.strong
  have hw := S.liquid.production_pos S.water.strong
  exact ⟨mul_pos (span_detects w b φ _ _ _ hp hφ hd (pos_of_mul_pos_left w.incident_positive hg.le)) hg,
    mul_pos (scaled_positive b _ _ _ hp hφ
      (span_detects w b φ _ _ _ hp hφ hd (pos_of_mul_pos_left w.transmitted_positive hw.le))) hw⟩

theorem reflection_strict (ho : S.Oriented) (hp : Continuous (φ b))
    (hφ : ∀ z, 0 ≤ φ b z) (hd : Detects w φ) :
    (0 < gasShock S 0 w.finish (φ b) ↔ S.gas.Z < S.liquid.Z S.gas.d) ∧
    (0 < returnShock w b (φ b) ↔ S.water.Z < Solid.impedance S.solid) := by
  constructor
  · constructor
    · intro h
      have e := pos_of_mul_pos_right h (span_nonneg _ _ _ hφ)
      rwa [Incident.reflectEntropy_pos,Fluid.load_Z] at e
    intro h
    have e := w.gas_reflection_positive.mpr h
    exact mul_pos (span_detects w b φ _ _ _ hp hφ hd
      (pos_of_mul_pos_left e (S.gas.reflectEntropy_nonneg _)))
      (pos_of_mul_pos_right e (span_nonneg _ _ _ w.probe_nonneg))
  constructor
  · intro h
    have e := pos_of_mul_pos_right h (scaled_span b _ _ _ hφ)
    rwa [Incident.reflectEntropy_pos,Stack.load,Solid.load_Z] at e
  intro h
  have e := (w.liquid_reflection_positive ho).mpr h
  exact mul_pos (scaled_positive b _ _ _ hp hφ (span_detects w b φ _ _ _ hp hφ hd
    (pos_of_mul_pos_left e (S.water.reflectEntropy_nonneg _))))
    (pos_of_mul_pos_right e (span_nonneg _ _ _ w.probe_nonneg))

theorem fronts_pos (hp : Continuous (φ b)) (hφ : ∀ z, 0 ≤ φ b z)
    (hd : Detects w φ) : 0 < fronts w b (φ b) := by
  obtain ⟨hg,hl⟩ := incident_strict w b φ hp hφ hd
  exact add_pos (add_pos_of_pos_of_nonneg hg
    (mul_nonneg (span_nonneg _ _ _ hφ) (S.gas.reflectEntropy_nonneg _)))
    (add_pos_of_pos_of_nonneg hl
      (mul_nonneg (scaled_span b _ _ _ hφ) (S.water.reflectEntropy_nonneg _)))

end Kasumi.Impact.Film.Second
#print axioms Kasumi.Impact.Film.Second.scaled_positive
#print axioms Kasumi.Impact.Film.Second.span_detects
#print axioms Kasumi.Impact.Film.Second.incident_strict
#print axioms Kasumi.Impact.Film.Second.reflection_strict
#print axioms Kasumi.Impact.Film.Second.fronts_pos
