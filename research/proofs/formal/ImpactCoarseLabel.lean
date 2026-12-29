import ImpactCoarseMaximum

/-! The incident gas has a continuous material coordinate even at
the moving compression front. Its Jacobian is the density ratio.
The mass-weighted integral of any continuous test of that coordinate
therefore becomes a uniform integral, also on cells cut by the front. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge MeasureTheory

variable {l r t : ℝ} {I : Incident} {f : Frame} {g : ℝ → ℝ}

theorem box_x (B : Base) (hl : l ≤ r) (g : ℝ → ℝ) :
    (∫ p, g (p 0) ∂box B l r) = area B * ∫ y in l..r, g y := by
  let E : ℝ × (Fin 2 → ℝ) ≃ᵐ Vec :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have hp : MeasurePreserving E :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm _
  have hs : E ⁻¹' Set.Icc ![l,B.a,B.c] ![r,B.b,B.d] =
      Set.Icc l r ×ˢ Set.Icc ![B.a,B.c] ![B.b,B.d] := by
    ext p
    rw [Set.mem_preimage,Set.mem_prod]
    constructor
    · rintro ⟨ha,hb⟩
      refine ⟨⟨ha 0,hb 0⟩,?_,?_⟩ <;> intro i <;> fin_cases i
      · exact ha 1
      · exact ha 2
      · exact hb 1
      · exact hb 2
    rintro ⟨hy,ha,hb⟩
    constructor <;> intro i <;> fin_cases i
    · exact hy.1
    · exact ha 0
    · exact ha 1
    · exact hy.2
    · exact hb 0
    · exact hb 1
  rw [box_set,←hp.setIntegral_preimage_emb E.measurableEmbedding,hs,Measure.volume_eq_prod,
    ←Measure.prod_restrict,intervalIntegral.integral_of_le hl,←integral_Icc_eq_integral_Ioc]
  change (∫ p : ℝ × (Fin 2 → ℝ), g p.1 ∂(volume.restrict (Set.Icc l r)).prod
    (volume.restrict (Set.Icc ![B.a,B.c] ![B.b,B.d]))) = _
  rw [integral_fun_fst]
  simp [Measure.real,Real.volume_Icc_pi,Fin.prod_univ_two,ENNReal.toReal_ofReal
    (sub_nonneg.mpr B.tall),ENNReal.toReal_ofReal (sub_nonneg.mpr B.deep),area,height]

theorem label_left (h : l ≤ I.s*t) : transported I t l = I.a.r I.d * (l-I.v*t) :=
  if_pos h

theorem label_right (h : I.s*t ≤ r) : transported I t r = r := by
  rcases h.eq_or_lt with he|he
  · rw [←he,label_left le_rfl,←sub_mul,←mul_assoc]
    exact congrArg (· * t) (I.a.mass I.strong.le)
  exact if_neg (not_le.mpr he)

def weightedLabel (f : Frame) (I : Incident) (t : ℝ) (g : ℝ → ℝ) (p : Vec) :=
  f.ρ p * g (transported I t (p 0))

theorem post_labels (B : Base) (hl : l ≤ r) (hr : r ≤ I.s*t)
    (hc : Cut f (box B l r) 0 (compressionFront I) (Plane (I.s*t))) (hg : Continuous g) :
    Integrable (weightedLabel f I t g) (box B l r) ∧
    (∫ p, weightedLabel f I t g p ∂box B l r) =
      I.a.ρ * area B * ∫ y in transported I t l..transported I t r, g y := by
  have he : weightedLabel f I t g =ᵐ[box B l r]
      (fun p => I.a.ρ * I.a.r I.d * g (I.a.r I.d * (p 0 - I.v*t))) := by
    filter_upwards [box_left B hr hc,ae_mono (box_sub B) (slab_ae l r)] with p hp hq
    rw [weightedLabel,hp,label_left (hq.2.1.trans hr)]
    rfl
  constructor
  · apply Integrable.congr _ he.symm
    rw [box_set]
    exact (show Continuous (fun p : Vec => I.a.ρ * I.a.r I.d * g
      (I.a.r I.d * (p 0-I.v*t))) by fun_prop).integrableOn_Icc
  have hp := I.a.r_pos I.strong.le
  rw [integral_congr_ae he,integral_const_mul,
    box_x B hl (fun y => g (I.a.r I.d * (y-I.v*t))),
    intervalIntegral.integral_comp_sub_right (fun y => g (I.a.r I.d * y)) (I.v*t),
    intervalIntegral.integral_comp_mul_left g hp.ne',smul_eq_mul,
    label_left (hl.trans hr),label_left hr]
  field_simp
  ring

theorem pre_labels (B : Base) (hl : l ≤ r) (ha : I.s*t ≤ l)
    (hc : Cut f (box B l r) 0 (compressionFront I) (Plane (I.s*t))) (hg : Continuous g) :
    Integrable (weightedLabel f I t g) (box B l r) ∧
    (∫ p, weightedLabel f I t g p ∂box B l r) =
      I.a.ρ * area B * ∫ y in transported I t l..transported I t r, g y := by
  have he : weightedLabel f I t g =ᵐ[box B l r] (fun p => I.a.ρ * g (p 0)) := by
    filter_upwards [box_right B ha hc,ae_mono (box_sub B) (slab_ae l r)] with p hp hq
    rw [weightedLabel,hp,label_right (ha.trans hq.1.le)]
    rfl
  constructor
  · apply Integrable.congr _ he.symm
    rw [box_set]
    exact (show Continuous (fun p : Vec => I.a.ρ * g (p 0)) by fun_prop).integrableOn_Icc
  rw [integral_congr_ae he,integral_const_mul,box_x B hl g,label_right ha,
    label_right (ha.trans hl),mul_assoc]

theorem label_integral (B : Base) (hl : l ≤ r)
    (hc : Cut f (box B l r) 0 (compressionFront I) (Plane (I.s*t))) (hg : Continuous g) :
    (∫ p, weightedLabel f I t g p ∂box B l r) =
      I.a.ρ * area B * ∫ y in transported I t l..transported I t r, g y := by
  rcases le_or_gt r (I.s*t) with hr|hr
  · exact (post_labels B hl hr hc hg).2
  rcases le_or_gt (I.s*t) l with ha|ha
  · exact (pre_labels B hl ha hc hg).2
  rw [box_join B ha.le hr.le] at hc ⊢
  obtain ⟨hi,hp⟩ := post_labels B ha.le le_rfl (cut_mono hc (Measure.le_add_right le_rfl)) hg
  obtain ⟨hj,hq⟩ := pre_labels B hr.le le_rfl (cut_mono hc (Measure.le_add_left le_rfl)) hg
  rw [integral_add_measure hi hj,hp,hq,←mul_add,
    intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)]

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.box_x
#print axioms Kasumi.Impact.Coarse.label_left
#print axioms Kasumi.Impact.Coarse.label_right
#print axioms Kasumi.Impact.Coarse.post_labels
#print axioms Kasumi.Impact.Coarse.pre_labels
#print axioms Kasumi.Impact.Coarse.label_integral
