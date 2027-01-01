import transmission_test
import Mathlib.MeasureTheory.Integral.Prod

/-! A continuous fan in reference space. The state and flux gradients
are densities in the same ray parameter. The characteristic identity
lets the tested balance pass from individual rays to their integral. -/
noncomputable section
namespace Kasumi.Release
open Kasumi.Transmission Set MeasureTheory

def rayPair (A c : ℝ → ℝ) (g l h : ℝ) (z : Probe) (s : ℝ) :=
  ∫ r in l..h, A r * ∫ y in g+c r*s..z.upper, z.φ y

def rayRate (B c : ℝ → ℝ) (g l h : ℝ) (z : Probe) (s : ℝ) :=
  ∫ r in l..h, B r * ∫ y in g+c r*s..z.upper, z.dφ y

theorem ray_product {B c : ℝ → ℝ} {l h : ℝ}
    (hb : ContinuousOn B (Icc l h)) (hc : ContinuousOn c (Icc l h)) (g s : ℝ) (z : Probe) :
    Integrable (Function.uncurry (fun t r : ℝ => B r * -z.φ (g+c r*t)))
      ((volume.restrict (Ioc 0 s)).prod (volume.restrict (Ioc l h))) := by
  rw [Measure.prod_restrict]
  have e : MapsTo Prod.snd (Icc 0 s ×ˢ Icc l h) (Icc l h) := fun _ hx => hx.2
  have hh : ContinuousOn (Function.uncurry (fun t r : ℝ => B r * -z.φ (g+c r*t)))
      (Icc 0 s ×ˢ Icc l h) :=
    (hb.comp continuousOn_snd e).mul ((probe_cont z).comp_continuousOn
      (continuousOn_const.add ((hc.comp continuousOn_snd e).mul continuousOn_fst))).neg
  exact (hh.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem ray_integrable {B c : ℝ → ℝ} {l h s : ℝ} (hl : l ≤ h) (hs : 0 ≤ s)
    (hb : ContinuousOn B (Icc l h)) (hc : ContinuousOn c (Icc l h)) (g : ℝ) (z : Probe) :
    IntervalIntegrable (rayRate B c g l h z) volume 0 s := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs]
  unfold rayRate
  simp only [flux_integral,intervalIntegral.integral_of_le hl]
  exact (ray_product hb hc g s z).integral_prod_left

theorem ray_balance {A B c : ℝ → ℝ} {l h s : ℝ} (hl : l ≤ h) (hs : 0 ≤ s)
    (ha : ContinuousOn A (Icc l h)) (hb : ContinuousOn B (Icc l h))
    (hc : ContinuousOn c (Icc l h)) (he : ∀ r ∈ Icc l h, B r = c r*A r)
    (g : ℝ) (z : Probe) :
    (∫ τ in (0:ℝ)..s, rayRate B c g l h z τ) = rayPair A c g l h z s - rayPair A c g l h z 0 := by
  have hp := probe_cont z
  have hd (x : ℝ) := intervalIntegral.integral_hasDerivAt_left
    (hp.intervalIntegrable x z.upper) hp.stronglyMeasurable.stronglyMeasurableAtFilter
      hp.continuousAt
  have hv : Continuous (fun x => ∫ y in x..z.upper, z.φ y) :=
    continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hj (t : ℝ) : IntegrableOn (fun r => A r * ∫ y in g+c r*t..z.upper, z.φ y) (Ioc l h) :=
    ((ha.mul (hv.comp_continuousOn (continuousOn_const.add
      (hc.mul continuousOn_const)))).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  simp only [rayRate,rayPair,flux_integral,intervalIntegral.integral_of_le hl,
    intervalIntegral.integral_of_le hs]
  rw [integral_integral_swap (ray_product hb hc g s z),← integral_sub (hj s) (hj 0)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  change (∫ τ in Ioc 0 s, B r * -z.φ (g+c r*τ)) =
    A r * (∫ y in g+c r*s..z.upper, z.φ y) - A r * ∫ y in (g+c r*0)..z.upper, z.φ y
  have ht (t : ℝ) : HasDerivAt (fun τ => A r * ∫ y in g+c r*τ..z.upper, z.φ y)
      (B r * -z.φ (g+c r*t)) t := by
    have hslope : HasDerivAt (fun τ => g+c r*τ) (c r) t := by
      simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (c r)).const_add g)
    refine (((hd _).comp t hslope).const_mul (A r)).congr_deriv ?_
    rw [he r (Ioc_subset_Icc_self hr)]
    ring
  have hcont : Continuous (fun τ => B r * -z.φ (g+c r*τ)) :=
    continuous_const.mul (hp.comp (continuous_const.add (continuous_const.mul continuous_id))).neg
  rw [← intervalIntegral.integral_of_le hs]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ht t)
    (hcont.intervalIntegrable _ _)

end Kasumi.Release
end
#print axioms Kasumi.Release.ray_product
#print axioms Kasumi.Release.ray_integrable
#print axioms Kasumi.Release.ray_balance
