import ImpactCoarseLabel

/-! The material-coordinate representation of transverse kinetic
variance is valid for a nonlinear incoming profile and all three
positions of a cell relative to the front. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge MeasureTheory

def gasCell (f : Frame) (B : Base) (I : Incident) (g : ℝ → ℝ) (t l r : ℝ) : Prop :=
  LayerCell f (box B l r) (compressionFront I) (I.s*t)
    (fun p => g (transported I t (p 0)))

variable {l r t : ℝ} {B : Base} {I : Incident} {f : Frame} {g : ℝ → ℝ}

theorem label_mass (hl : l ≤ r) (h : gasCell f B I g t l r) :
    massCell f (box B l r) = I.a.ρ * area B * (transported I t r - transported I t l) := by
  have he := label_integral B hl h.cut (continuous_const (y := (1:ℝ)))
  simpa only [weightedLabel,mul_one,intervalIntegral.integral_const,smul_eq_mul] using he

theorem label_center (hl : l ≤ r) (h : gasCell f B I g t l r)
    (hg : Continuous g) (c : ℝ) :
    I.a.ρ * area B * (∫ y in transported I t l..transported I t r, (g y-c)^2) =
      2 * variance f (box B l r) 2 +
        massCell f (box B l r) * (mean f (box B l r) 2 - c)^2 := by
  have he : weightedLabel f I t (fun y => (g y-c)^2) =ᵐ[box B l r]
      fun p => 2 * centered f 2 c p := by
    filter_upwards [h.transverse] with p hp
    rw [weightedLabel,centered,hp]
    ring
  rw [←label_integral B hl h.cut (show Continuous (fun y => (g y-c)^2) by fun_prop),
    integral_congr_ae he,integral_const_mul,parallel_axis h.moments]
  ring

theorem label_variance (hl : l ≤ r) (h : gasCell f B I g t l r) (hg : Continuous g) :
    variance f (box B l r) 2 = I.a.ρ * area B *
      (∫ y in transported I t l..transported I t r, (g y-mean f (box B l r) 2)^2) / 2 := by
  rw [label_center hl h hg]
  ring

theorem label_excess (hl : l ≤ r) (h : gasCell f B I g t l r) (hg : Continuous g) :
    resolved f (box B l r) - thermalCell f (box B l r) =
      jumpCost (compressionFront I) ((box B l r).real (Plane (I.s*t)))
        ((box B l r).real (Plane (I.s*t))ᶜ) +
      I.a.ρ * area B * (∫ y in transported I t l..transported I t r,
        (g y-mean f (box B l r) 2)^2) / 2 := by
  rw [axial_cut h.moments h.cut h.middle,label_variance hl h hg]

def pairEnergy (f : Frame) (μ : Measure Vec) (g : ℝ → ℝ) (z : ℝ) :=
  2 * variance f μ 2 + massCell f μ * (mean f μ 2 - g z)^2

theorem pair_integral (hl : l ≤ r) (h : gasCell f B I g t l r) (hg : Continuous g) :
    (∫ z in transported I t l..transported I t r, pairEnergy f (box B l r) g z) =
      4 * (transported I t r - transported I t l) * variance f (box B l r) 2 := by
  have he (z : ℝ) : (mean f (box B l r) 2 - g z)^2 = (g z-mean f (box B l r) 2)^2 :=
    by ring
  have hu : Continuous (fun z => massCell f (box B l r) * (g z-mean f (box B l r) 2)^2) := by
    fun_prop
  simp only [pairEnergy,he]
  rw [intervalIntegral.integral_add intervalIntegrable_const (hu.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    label_mass hl h]
  have hv := label_center hl h hg (mean f (box B l r) 2)
  simp only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at hv
  linear_combination (transported I t r - transported I t l) * hv

def referencePair (a b C z : ℝ) := C * ((b-z)^3-(a-z)^3) / 3

theorem reference_inner (a b C z : ℝ) :
    (∫ y in a..b, C*(y-z)^2) = referencePair a b C z := by
  have hd (y : ℝ) : HasDerivAt (fun u => C*(u-z)^3/3) (C*(y-z)^2) y := by
    apply (((((hasDerivAt_id' y).sub_const z).pow 3).const_mul C).div_const 3).congr_deriv
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold referencePair
  ring

theorem reference_outer (a b C : ℝ) :
    (∫ z in a..b, referencePair a b C z) = C*(b-a)^4/6 := by
  have hd (z : ℝ) :
      HasDerivAt (fun u => C*((a-u)^4-(b-u)^4)/12) (referencePair a b C z) z := by
    apply ((((((hasDerivAt_id' z).const_sub a).pow 4).sub
      (((hasDerivAt_id' z).const_sub b).pow 4)).const_mul C).div_const 12).congr_deriv
    unfold referencePair
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
    (Continuous.intervalIntegrable (by unfold referencePair; fun_prop) _ _)]
  ring

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.label_mass
#print axioms Kasumi.Impact.Coarse.label_center
#print axioms Kasumi.Impact.Coarse.label_variance
#print axioms Kasumi.Impact.Coarse.label_excess
#print axioms Kasumi.Impact.Coarse.pair_integral
#print axioms Kasumi.Impact.Coarse.reference_inner
#print axioms Kasumi.Impact.Coarse.reference_outer
