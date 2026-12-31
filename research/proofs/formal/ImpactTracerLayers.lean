import ImpactTracerResolved
import ImpactTracerCapacity

/-! Exact time marginals of arbitrary integrable material labels.
In particular the inventory in a measurable sublayer is the
sublayer width times the inventory in the entire strip. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

variable {g : ℝ → ℝ}

theorem unit_integrable (a : ℝ) : IntegrableOn (fun _ => a) (Set.Icc (0:ℝ) 1) volume :=
  integrableOn_const.mpr (.inr measure_Icc_lt_top)

theorem unit_mean (a : ℝ) : (∫ _ in Set.Icc (0:ℝ) 1, a) = a := by
  rw [setIntegral_const,Real.volume_real_Icc_of_le zero_le_one,sub_zero,one_smul]

theorem first_coordinate (hg : IntegrableOn g (Set.Icc (0:ℝ) 1) volume) :
    IntegrableOn (fun y => g y.1) crossSquare volume ∧
    (∫ y in crossSquare, g y.1) = ∫ s in Set.Icc (0:ℝ) 1, g s := by
  constructor
  · rw [IntegrableOn,crossSquare,Measure.volume_eq_prod,←Measure.prod_restrict]
    simpa only [mul_one] using Integrable.mul_prod hg (unit_integrable 1)
  rw [crossSquare,Measure.volume_eq_prod]
  simpa only [mul_one,unit_mean] using
    setIntegral_prod_mul (μ := volume) (ν := volume) g (fun _ : ℝ => (1:ℝ))
      (Set.Icc (0:ℝ) 1) (Set.Icc (0:ℝ) 1)

theorem bounded_integrable (hg : Measurable g) (hb : BoundedTag g) :
    IntegrableOn g (Set.Icc (0:ℝ) 1) volume := by
  obtain ⟨C,hC⟩ := hb
  have hv : ∀ᵐ s ∂volume.restrict (Set.Icc (0:ℝ) 1), ‖g s‖ ≤ C :=
    (ae_restrict_mem measurableSet_Icc).mono hC
  simpa only [mul_one] using Integrable.bdd_mul' (unit_integrable 1)
    hg.aestronglyMeasurable hv

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) {f : ℝ → ℝ}

theorem tagged_marginal (m : Matter) (h : S.Oriented) (hf : Continuous f)
    (hg : IntegrableOn g (Set.Icc (0:ℝ) 1) volume) :
    timeMoment w f (taggedMass d w b i m g 0)
      ((∫ s in Set.Icc (0:ℝ) 1, g s) * ∫ t in w.start..w.finish, stock w m t * f t) := by
  obtain ⟨hi,he⟩ := first_coordinate hg
  have ht := mass_resolved d w b i m h hf _ hi
  rw [he] at ht
  simpa only [timeMoment,taggedMass,mul_left_comm (f _) (g _) _] using ht

theorem sublayer_marginal (m : Matter) (h : S.Oriented) (hf : Continuous f)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ z in w.box ∩ {z | z 2 ∈ s}, f (z 0) * materialMass d w b i m 0 z) =
      volume.real (Set.Icc (0:ℝ) 1 ∩ s) * ∫ t in w.start..w.finish, stock w m t * f t := by
  have hi := Integrable.indicator (unit_integrable 1) hs
  have he := (tagged_marginal d w b i m h hf hi).2
  have hm : MeasurableSet {z : X | z 2 ∈ s} := (measurable_pi_apply _) hs
  rw [setIntegral_indicator hs,setIntegral_const,smul_eq_mul,mul_one] at he
  rw [←setIntegral_indicator hm,←he]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h' : z 2 ∈ s <;> simp [Set.indicator,taggedMass,h']

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.unit_integrable
#print axioms Kasumi.Impact.Solution.unit_mean
#print axioms Kasumi.Impact.Solution.first_coordinate
#print axioms Kasumi.Impact.Solution.bounded_integrable
#print axioms Kasumi.Impact.Solution.tagged_marginal
#print axioms Kasumi.Impact.Solution.sublayer_marginal
