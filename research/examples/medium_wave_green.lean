import medium_wave_field
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-! Integral balance in coordinates (t,s) with s = x - D t.
The test derivative along t is in these moving coordinates. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Wave
open Reaction Material MeasureTheory Set
open NormalTrace (j u localState)

def dt (P : Profile) (p : ℝ × ℝ) := fderiv ℝ P p (1,0)
def ds (P : Profile) (p : ℝ × ℝ) := fderiv ℝ P p (0,1)

theorem time_partial {P : Profile} (hp : ContDiff ℝ 1 P) (t s : ℝ) :
    HasDerivAt (fun r => P (r,s)) (dt P (t,s)) t :=
  (hp.differentiable le_rfl (t,s)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t s))

theorem space_partial {P : Profile} (hp : ContDiff ℝ 1 P) (t s : ℝ) :
    HasDerivAt (fun r => P (t,r)) (ds P (t,s)) s :=
  (hp.differentiable le_rfl (t,s)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s t).prodMk (hasDerivAt_id' s))

variable {A B l r : ℝ} {P Q φ : Profile}

def pairing (A B l r : ℝ) (P : Profile) :=
  ∫ t in A..B, ∫ s in l..r, P (t,s)

theorem box_integrable (hp : Continuous P) (A B l r : ℝ) :
    Integrable P ((volume.restrict (Ioc A B)).prod (volume.restrict (Ioc l r))) := by
  rw [Measure.prod_restrict]
  exact (hp.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem pairing_sum (ht : A ≤ B) (hx : l ≤ r) (hp : Continuous P) (hq : Continuous Q) :
    pairing A B l r (P+Q) = pairing A B l r P + pairing A B l r Q := by
  have hi {V : Profile} (hv : Continuous V) :
      IntervalIntegrable (fun t => ∫ s in l..r, V (t,s)) volume A B := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    simp only [intervalIntegral.integral_of_le hx]
    exact (box_integrable hv A B l r).integral_prod_left
  unfold pairing
  rw [← intervalIntegral.integral_add (hi hp) (hi hq)]
  apply intervalIntegral.integral_congr
  intro t _
  exact intervalIntegral.integral_add
    ((hp.comp (continuous_const.prodMk continuous_id)).intervalIntegrable l r)
    ((hq.comp (continuous_const.prodMk continuous_id)).intervalIntegrable l r)

theorem rectangle (ht : A ≤ B) (hx : l ≤ r) (hp : ContDiff ℝ 1 P) (hq : ContDiff ℝ 1 Q)
    (ha : ∀ s ∈ Icc l r, P (A,s) = 0) (hb : ∀ s ∈ Icc l r, P (B,s) = 0) :
    pairing A B l r (dt P + ds Q) = ∫ t in A..B, Q (t,r) - Q (t,l) := by
  have hc : Continuous (dt P) := (hp.continuous_fderiv le_rfl).clm_apply continuous_const
  have hd : Continuous (ds Q) := (hq.continuous_fderiv le_rfl).clm_apply continuous_const
  have he : pairing A B l r (dt P) = 0 := by
    have hs : pairing A B l r (dt P) = ∫ s in l..r, ∫ t in A..B, dt P (t,s) := by
      simp only [pairing,intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le hx]
      exact integral_integral_swap (f:=fun t s => dt P (t,s)) (box_integrable hc A B l r)
    rw [hs]
    refine Eq.trans ?_ (show (∫ _s in l..r, (0:ℝ)) = 0 by simp)
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx]
    intro s h
    have hi : Continuous (fun t => dt P (t,s)) := hc.comp (continuous_id.prodMk continuous_const)
    dsimp only
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => time_partial hp t s)
      (hi.intervalIntegrable A B),hb s h,ha s h,sub_zero]
  rw [pairing_sum ht hx hc hd,he,zero_add]
  apply intervalIntegral.integral_congr
  intro t _
  have hi : Continuous (fun s => ds Q (t,s)) := hd.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => space_partial hq t s)
    (hi.intervalIntegrable l r)

theorem by_parts (ht : A ≤ B) (hx : l ≤ r) (hp : ContDiff ℝ 1 P) (hq : ContDiff ℝ 1 Q)
    (hd : ∀ t s, dt P (t,s) + ds Q (t,s) = 0)
    (hφ : ContDiff ℝ 1 φ) (ha : ∀ s ∈ Icc l r, φ (A,s) = 0)
    (hb : ∀ s ∈ Icc l r, φ (B,s) = 0) :
    pairing A B l r (P * dt φ + Q * ds φ) =
      ∫ t in A..B, Q (t,r)*φ (t,r) - Q (t,l)*φ (t,l) := by
  have he : P * dt φ + Q * ds φ = dt (P*φ) + ds (Q*φ) := by
    funext ⟨t,s⟩
    have ht' := (time_partial (hp.mul hφ) t s).unique
      ((time_partial hp t s).mul (time_partial hφ t s))
    have hs' := (space_partial (hq.mul hφ) t s).unique
      ((space_partial hq t s).mul (space_partial hφ t s))
    simp only [Pi.add_apply,Pi.mul_apply]
    change dt (P*φ) (t,s) = _ at ht'
    change ds (Q*φ) (t,s) = _ at hs'
    rw [ht',hs']
    linear_combination -φ (t,s) * hd t s
  rw [he]
  exact rectangle ht hx (hp.mul hφ) (hq.mul hφ) (fun s h => by simp [ha s h])
    (fun s h => by simp [hb s h])

end Kasumi.FreeBoundary.Medium.Wave
end
#print axioms Kasumi.FreeBoundary.Medium.Wave.time_partial
#print axioms Kasumi.FreeBoundary.Medium.Wave.space_partial
#print axioms Kasumi.FreeBoundary.Medium.Wave.box_integrable
#print axioms Kasumi.FreeBoundary.Medium.Wave.pairing_sum
#print axioms Kasumi.FreeBoundary.Medium.Wave.rectangle
#print axioms Kasumi.FreeBoundary.Medium.Wave.by_parts
