import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace Kasumi.Rectangle
open MeasureTheory Set

/-! The fundamental theorem of calculus on coordinate lines and Fubini
give a rectangular balance. No mixed derivative is required. -/
variable {t₀ t₁ l r : ℝ} {P : ℝ → ℝ → ℝ}

theorem rectangle_integrable
    (hp : ContinuousOn (Function.uncurry P) (Icc t₀ t₁ ×ˢ Icc l r)) :
    Integrable (Function.uncurry P)
      ((volume.restrict (Ioc t₀ t₁)).prod (volume.restrict (Ioc l r))) := by
  rw [Measure.prod_restrict]
  have hi := hp.integrableOn_compact (μ:=volume.prod volume) (isCompact_Icc.prod isCompact_Icc)
  exact hi.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem outer (ht : t₀ ≤ t₁) (hx : l ≤ r) {P : ℝ → ℝ → ℝ}
    (hp : ContinuousOn (Function.uncurry P) (Icc t₀ t₁ ×ˢ Icc l r)) :
    IntervalIntegrable (fun t => ∫ x in l..r, P t x) volume t₀ t₁ := by
  simp only [intervalIntegrable_iff_integrableOn_Ioc_of_le ht,intervalIntegral.integral_of_le hx]
  exact (rectangle_integrable hp).integral_prod_left

theorem timeSlice (ht : t₀ ≤ t₁)
    (hp : ContinuousOn (Function.uncurry P) (Icc t₀ t₁ ×ˢ Icc l r)) {x : ℝ} (hx : x ∈ Icc l r) :
    IntervalIntegrable (fun t => P t x) volume t₀ t₁ := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ht]
  exact hp.comp ((continuous_id.prodMk (continuous_const (y:=x))).continuousOn)
    (fun _ h => ⟨h,hx⟩)

theorem spaceSlice (hx : l ≤ r)
    (hp : ContinuousOn (Function.uncurry P) (Icc t₀ t₁ ×ˢ Icc l r)) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    IntervalIntegrable (P t) volume l r := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hx]
  exact hp.comp (((continuous_const (y:=t)).prodMk continuous_id).continuousOn)
    (fun _ h => ⟨ht,h⟩)

theorem swap (ht : t₀ ≤ t₁) (hx : l ≤ r)
    (hp : ContinuousOn (Function.uncurry P) (Icc t₀ t₁ ×ˢ Icc l r)) :
    (∫ t in t₀..t₁, ∫ x in l..r, P t x) = ∫ x in l..r, ∫ t in t₀..t₁, P t x := by
  simp only [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le hx]
  exact integral_integral_swap (rectangle_integrable hp)

theorem add (ht : t₀ ≤ t₁) (hx : l ≤ r) {Q : ℝ → ℝ → ℝ}
    (hp : ContinuousOn (Function.uncurry P) (Icc t₀ t₁ ×ˢ Icc l r))
    (hq : ContinuousOn (Function.uncurry Q) (Icc t₀ t₁ ×ˢ Icc l r)) :
    (∫ t in t₀..t₁, ∫ x in l..r, P t x + Q t x) =
      (∫ t in t₀..t₁, ∫ x in l..r, P t x) + ∫ t in t₀..t₁, ∫ x in l..r, Q t x := by
  simp only [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le hx]
  exact integral_integral_add (rectangle_integrable hp) (rectangle_integrable hq)

theorem gaussInterior (ht : t₀ ≤ t₁) (hx : l ≤ r) (U F P Q : ℝ → ℝ → ℝ)
    (hU : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Icc l r, HasDerivAt (fun s => U s x) (P t x) t)
    (hF : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ Ioo l r, HasDerivAt (F t) (Q t x) x)
    (hp : ContinuousOn (Function.uncurry P) (Icc t₀ t₁ ×ˢ Icc l r))
    (hq : ContinuousOn (Function.uncurry Q) (Icc t₀ t₁ ×ˢ Icc l r))
    (hu : ContinuousOn (Function.uncurry U) (Icc t₀ t₁ ×ˢ Icc l r))
    (hf : ContinuousOn (Function.uncurry F) (Icc t₀ t₁ ×ˢ Icc l r)) :
    (∫ x in l..r, U t₁ x) - (∫ x in l..r, U t₀ x) +
      (∫ t in t₀..t₁, (F t r - F t l)) = (∫ t in t₀..t₁, ∫ x in l..r, (P t x + Q t x)) := by
  rw [add ht hx hp hq,swap ht hx hp]
  congr 1
  · rw [←intervalIntegral.integral_sub (spaceSlice hx hu (right_mem_Icc.mpr ht))
      (spaceSlice hx hu (left_mem_Icc.mpr ht))]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx]
    intro x hx'
    have hcu : ContinuousOn (fun t => U t x) (Icc t₀ t₁) :=
      hu.comp ((continuous_id.prodMk (continuous_const (y:=x))).continuousOn)
        (fun _ h => ⟨h,hx'⟩)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcu
      (fun t ht' => hU t ht' x hx') (timeSlice ht hp hx')).symm
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro t ht'
  have hcf : ContinuousOn (F t) (Icc l r) :=
    hf.comp (((continuous_const (y:=t)).prodMk continuous_id).continuousOn)
      (fun _ h => ⟨ht',h⟩)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hcf
    (hF t ht') (spaceSlice hx hq ht')).symm

theorem gauss (ht : t₀ ≤ t₁) (hx : l ≤ r) (U F P Q : ℝ → ℝ → ℝ)
    (hU : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ Icc l r, HasDerivAt (fun s => U s x) (P t x) t)
    (hF : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ Icc l r, HasDerivAt (F t) (Q t x) x)
    (hp : ContinuousOn (Function.uncurry P) (Icc t₀ t₁ ×ˢ Icc l r))
    (hq : ContinuousOn (Function.uncurry Q) (Icc t₀ t₁ ×ˢ Icc l r))
    (hu : ContinuousOn (Function.uncurry U) (Icc t₀ t₁ ×ˢ Icc l r))
    (hf : ContinuousOn (Function.uncurry F) (Icc t₀ t₁ ×ˢ Icc l r)) :
    (∫ x in l..r, U t₁ x) - (∫ x in l..r, U t₀ x) +
      (∫ t in t₀..t₁, (F t r - F t l)) = (∫ t in t₀..t₁, ∫ x in l..r, (P t x + Q t x)) := by
  exact gaussInterior ht hx U F P Q (fun t ht' => hU t (mem_Icc_of_Ioo ht'))
    (fun t ht' x hx' => hF t ht' x (mem_Icc_of_Ioo hx')) hp hq hu hf

end Kasumi.Rectangle
#print axioms Kasumi.Rectangle.rectangle_integrable
#print axioms Kasumi.Rectangle.outer
#print axioms Kasumi.Rectangle.timeSlice
#print axioms Kasumi.Rectangle.spaceSlice
#print axioms Kasumi.Rectangle.swap
#print axioms Kasumi.Rectangle.add
#print axioms Kasumi.Rectangle.gaussInterior
#print axioms Kasumi.Rectangle.gauss
