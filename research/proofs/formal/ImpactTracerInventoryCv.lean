import ImpactTracerLayers

/-! The mass-weighted transported heat capacity is the same on
the two strips. The two label distributions are mirror images. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

def meanCv (A : Fluid) := ∫ s in Set.Icc (0:ℝ) 1, capacityTag A true s

theorem capacity_reflection (A : Fluid) (s : ℝ) :
    capacityTag A false s = capacityTag A true (1-s) := by
  simp [capacityTag,effCv,factor,y,sign]
  ring_nf

theorem capacity_law (A : Fluid) (b : Bool) (G : ℝ → ℝ) :
    (∫ s in Set.Icc (0:ℝ) 1, G (capacityTag A b s)) =
      ∫ s in Set.Icc (0:ℝ) 1, G (capacityTag A true s) := by
  cases b
  · simp only [capacity_reflection,integral_Icc_eq_integral_Ioc,
      ←intervalIntegral.integral_of_le zero_le_one]
    exact (intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun s => G (capacityTag A true s)) 1).trans (by simp)
  rfl

theorem mean_capacity (A : Fluid) (b : Bool) :
    (∫ s in Set.Icc (0:ℝ) 1, capacityTag A b s) = meanCv A :=
  capacity_law A b id

theorem mean_bounds (A : Fluid) : meanCv A ∈ Set.Icc (A.g.cv / 3) (2 * A.g.cv / 3) := by
  have hi := bounded_integrable (capacity_measurable A true) (capacity_bounded A true)
  constructor
  · rw [←unit_mean (A.g.cv / 3)]
    exact setIntegral_mono_on (unit_integrable _) hi measurableSet_Icc
      (fun s hs => (capacity_range A true ![0,0,s,0] hs).1)
  rw [←unit_mean (2 * A.g.cv / 3)]
  exact setIntegral_mono_on hi (unit_integrable _) measurableSet_Icc
    (fun s hs => (capacity_range A true ![0,0,s,0] hs).2)

theorem mean_positive (A : Fluid) : 0 < meanCv A :=
  (div_pos A.g.capacity (by norm_num : (0:ℝ) < 3)).trans_le (mean_bounds A).1

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) {f : ℝ → ℝ}

theorem capacity_marginal (h : S.Oriented) (hf : Continuous f) :
    timeMoment w f (capacityMass d w b i 0)
      (meanCv S.liquid * waterMass S * ∫ t in w.start..w.finish, f t) := by
  have hg := bounded_integrable (capacity_measurable S.liquid b) (capacity_bounded S.liquid b)
  have ht := tagged_marginal d w b i .liquid h hf hg
  rw [mean_capacity] at ht
  simp only [stock,feed,if_neg (by decide : Matter.liquid ≠ .gas),mul_zero,add_zero,
    intervalIntegral.integral_const_mul] at ht
  rw [capacity_tag,mul_assoc]
  exact ht

theorem capacity_total (h : S.Oriented) :
    (∫ z in w.box, capacityMass d w b i 0 z) =
      meanCv S.liquid * waterMass S * elapsed w := by
  simpa only [one_mul,time_integral] using
    (capacity_marginal d w b i h (continuous_const (y := (1:ℝ)))).2

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.capacity_reflection
#print axioms Kasumi.Impact.Solution.capacity_law
#print axioms Kasumi.Impact.Solution.mean_capacity
#print axioms Kasumi.Impact.Solution.mean_bounds
#print axioms Kasumi.Impact.Solution.mean_positive
#print axioms Kasumi.Impact.Solution.capacity_marginal
#print axioms Kasumi.Impact.Solution.capacity_total
