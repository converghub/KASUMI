import transmission_front
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Tested balances in material space. A profile is the left constant
state plus a sum of jumps times right half-line indicators. The constant
contribution cancels from time differences and from flux testing. -/
noncomputable section
namespace Kasumi.Transmission
open Set MeasureTheory intervalIntegral

structure Probe where
  φ : ℝ → ℝ
  dφ : ℝ → ℝ
  upper : ℝ
  regular : Continuous dφ
  slope : ∀ x, HasDerivAt φ (dφ x) x
  vanishes : φ upper = 0

structure Mix where
  strain : ℝ
  force : ℝ
  power : ℝ

def value (w : Mix) (l : Trace) :=
  w.strain * stretch l + w.force * momentum l + w.power * energy l

def flux (w : Mix) (l : Trace) :=
  -w.strain*l.u + w.force*l.p + w.power*(l.p*l.u)

def jumpTest (w : Mix) (z : Probe) (f : Front) (t : ℝ) :=
  (value w f.r - value w f.l) * ∫ x in point f t..z.upper, z.φ x

def production (w : Mix) (z : Probe) (f : Front) (t : ℝ) :=
  (flux w f.r - flux w f.l) * (∫ x in point f t..z.upper, z.dφ x) -
    w.power*f.heat*z.φ (point f t)

def pairing (w : Mix) (z : Probe) (fs : List Front) (t : ℝ) :=
  (fs.map fun f => jumpTest w z f t).sum

def rate (w : Mix) (z : Probe) (fs : List Front) (t : ℝ) :=
  (fs.map fun f => production w z f t).sum

theorem probe_cont (z : Probe) : Continuous z.φ :=
  continuous_iff_continuousAt.mpr fun t => (z.slope t).continuousAt

theorem flux_integral (z : Probe) (x : ℝ) :
    (∫ y in x..z.upper, z.dφ y) = -z.φ x := by
  rw [integral_eq_sub_of_hasDerivAt (fun y _ => z.slope y)
    (z.regular.intervalIntegrable _ _),z.vanishes,zero_sub]

theorem front_derivative (w : Mix) (z : Probe) {f : Front} (hf : Fits f) (t : ℝ) :
    HasDerivAt (jumpTest w z f) (production w z f t) t := by
  have h := probe_cont z
  have hd : HasDerivAt (point f) f.d t := by
    simpa only [point,mul_one] using (((hasDerivAt_id' t).const_mul f.d).const_add f.origin)
  have he := integral_hasDerivAt_left (h.intervalIntegrable (point f t) z.upper)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  refine (((he.comp t hd).const_mul (value w f.r - value w f.l))).congr_deriv ?_
  rw [production,flux_integral]
  unfold value flux
  linear_combination z.φ (point f t) *
    (w.strain * hf.kin + w.force * hf.force + w.power * hf.work)

theorem weak_derivative (w : Mix) (z : Probe) {fs : List Front}
    (h : ∀ f ∈ fs, Fits f) (t : ℝ) :
    HasDerivAt (pairing w z fs) (rate w z fs t) t := by
  induction fs with
  | nil => simpa [pairing,rate] using hasDerivAt_const t (0:ℝ)
  | cons f fs ih =>
    simpa only [pairing,rate,List.map_cons,List.sum_cons] using
      (front_derivative w z (h f List.mem_cons_self) t).add
        (ih (fun g hg => h g (List.mem_cons_of_mem _ hg)))

theorem rate_cont (w : Mix) (z : Probe) (fs : List Front) :
    Continuous (rate w z fs) := by
  induction fs with
  | nil => exact continuous_const (y := (0:ℝ))
  | cons f fs ih =>
    have hc := (probe_cont z).comp (show Continuous (point f) by unfold point; fun_prop)
    have hh : Continuous (production w z f) := by
      unfold production
      simp only [flux_integral]
      exact (continuous_const.mul hc.neg).sub (continuous_const.mul hc)
    simpa only [rate,List.map_cons,List.sum_cons] using hh.add ih

theorem weak_interval (w : Mix) (z : Probe) {fs : List Front}
    (h : ∀ f ∈ fs, Fits f) (s t : ℝ) :
    (∫ τ in s..t, rate w z fs τ) = pairing w z fs t - pairing w z fs s :=
  integral_eq_sub_of_hasDerivAt (fun τ _ => weak_derivative w z h τ)
    ((rate_cont w z fs).intervalIntegrable _ _)

theorem loss_sign (w : Mix) (z : Probe) {fs : List Front}
    (h : ∀ f ∈ fs, Fits f) (t : ℝ) (hw : 0 ≤ w.power) (hz : ∀ x, 0 ≤ z.φ x) :
    rate w z fs t ≤ (fs.map fun f =>
      (flux w f.r - flux w f.l) * (∫ x in point f t..z.upper, z.dφ x)).sum := by
  induction fs with
  | nil => simp [rate]
  | cons f fs ih =>
    simp only [rate,List.map_cons,List.sum_cons]
    exact add_le_add (sub_le_self _ (mul_nonneg
      (mul_nonneg hw (h f List.mem_cons_self).entropy) (hz _)))
      (ih (fun g hg => h g (List.mem_cons_of_mem _ hg)))

end Kasumi.Transmission
end
#print axioms Kasumi.Transmission.probe_cont
#print axioms Kasumi.Transmission.flux_integral
#print axioms Kasumi.Transmission.front_derivative
#print axioms Kasumi.Transmission.weak_derivative
#print axioms Kasumi.Transmission.rate_cont
#print axioms Kasumi.Transmission.weak_interval
#print axioms Kasumi.Transmission.loss_sign
