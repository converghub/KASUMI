import ImpactTracerHeat

/-! Factor the transverse unit square out of physical space-time.
Only the density used in the integral needs to be uniform in the
two transverse coordinates. The velocity can vary across the strip. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

def crossCoords : ((ℝ × ℝ) × (Fin 2 → ℝ)) ≃ᵐ X :=
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm).trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 2).symm)

def crossSquare := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1

def longitudinal {S : Stack} (w : Window S) :=
  {p : Fin 2 → ℝ | p 0 ∈ Set.Icc w.start w.finish ∧ p 1 ∈ Set.Icc w.left w.right}

def AxialDensity (F : Scalar) : Prop :=
  ∀ z p, z 0 = p 0 → z 1 = p 1 → F z = F p

def axialPart (F : Scalar) (p : Fin 2 → ℝ) := F ![p 0,p 1,0,0]

theorem cross_preserving : MeasurePreserving crossCoords := by
  have h₃ := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm _
  have h₄ := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 2).symm _
  have h := (MeasurePreserving.id (volume : Measure ℝ)).prod h₃
  exact (h₄.comp h).comp volume_preserving_prodAssoc

theorem cross_one : (volume.restrict crossSquare).real Set.univ = 1 := by
  rw [Measure.real,Measure.restrict_apply_univ,crossSquare,Measure.volume_eq_prod,Measure.prod_prod]
  simp

variable {S : Stack} (w : Window S) {F : Scalar} {g : ℝ × ℝ → ℝ}

theorem cross_boxes : crossCoords ⁻¹' w.box = crossSquare ×ˢ longitudinal w := by
  ext p
  simp only [Set.mem_preimage,Window.box,region,Set.mem_setOf_eq,still_pos]
  change (p.2 0 ∈ Set.Icc w.start w.finish ∧ p.2 1 ∈ Set.Icc w.left w.right ∧
    p.1.1 ∈ Set.Icc (0:ℝ) 1 ∧ p.1.2 ∈ Set.Icc (0:ℝ) 1) ↔ _
  rw [←and_assoc]
  exact and_comm

theorem cross_eval (hf : AxialDensity F) (p : (ℝ × ℝ) × (Fin 2 → ℝ)) :
    F (crossCoords p) = axialPart F p.2 := hf _ _ rfl rfl

theorem cross_integrable (hf : AxialDensity F) (hi : IntegrableOn F w.box volume) :
    IntegrableOn (axialPart F) (longitudinal w) volume := by
  have h := (cross_preserving.integrableOn_comp_preimage crossCoords.measurableEmbedding).mpr hi
  rw [cross_boxes,IntegrableOn,Measure.volume_eq_prod,←Measure.prod_restrict] at h
  have he : F ∘ crossCoords = fun p => axialPart F p.2 := funext (cross_eval hf)
  rw [he] at h
  simpa only [integral_const,cross_one,one_smul] using h.integral_prod_right

theorem cross_integral (hf : AxialDensity F) :
    (∫ z in w.box, F z) = ∫ p in longitudinal w, axialPart F p := by
  rw [←cross_preserving.setIntegral_preimage_emb crossCoords.measurableEmbedding,
    cross_boxes,Measure.volume_eq_prod,←Measure.prod_restrict]
  simp only [cross_eval hf,integral_fun_snd,cross_one,one_smul]

theorem cross_factor (hf : AxialDensity F) (hi : IntegrableOn F w.box volume)
    (hg : IntegrableOn g crossSquare volume) :
    IntegrableOn (fun z => g (z 2,z 3) * F z) w.box volume ∧
    (∫ z in w.box, g (z 2,z 3) * F z) = (∫ y in crossSquare, g y) * (∫ z in w.box, F z) := by
  constructor
  · apply (cross_preserving.integrableOn_comp_preimage crossCoords.measurableEmbedding).mp
    rw [cross_boxes,IntegrableOn,Measure.volume_eq_prod,←Measure.prod_restrict]
    simp only [Function.comp_def,cross_eval hf]
    exact Integrable.mul_prod hg (cross_integrable w hf hi)
  rw [←cross_preserving.setIntegral_preimage_emb crossCoords.measurableEmbedding,
    cross_boxes,cross_integral w hf,Measure.volume_eq_prod]
  simp only [cross_eval hf]
  exact setIntegral_prod_mul g (axialPart F) _ _

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.cross_preserving
#print axioms Kasumi.Impact.Solution.cross_one
#print axioms Kasumi.Impact.Solution.cross_boxes
#print axioms Kasumi.Impact.Solution.cross_eval
#print axioms Kasumi.Impact.Solution.cross_integrable
#print axioms Kasumi.Impact.Solution.cross_integral
#print axioms Kasumi.Impact.Solution.cross_factor
