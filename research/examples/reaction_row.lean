import reaction_load
import free_elastic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A nonlinear secant stress is conjugate to the change of stored
energy. The aperture measures area in the same units as the mass.
Each damped row belongs to one of four material channels. -/
noncomputable section
namespace Kasumi.Reaction

inductive Channel where
  | drag | fluid | solid | slip
  deriving DecidableEq

structure Law where
  k : ℝ
  q : ℝ
  d : ℝ
  area : ℝ
  wind : ℝ
  kind : Channel
  spring : 0 ≤ k
  fourth : 0 ≤ q
  passive : 0 ≤ d
  aperture : 0 ≤ area

namespace Law
variable (l : Law)

def energy (s : ℝ) := l.k * s^2/2 + l.q * s^4/4
def secant (s t : ℝ) := l.k * (s+t)/2 + l.q * (s+t) * (s^2+t^2)/4
def load (w : ℝ) := l.area * push (l.wind-w)
def shock (w : ℝ) := l.area * heat (l.wind-w)
def visc (w : ℝ) := l.d * w^2
def force (h s w : ℝ) := l.secant s (s+h*w) + l.d*w - l.load w

theorem energy_nonneg (s : ℝ) : 0 ≤ l.energy s := by
  have hk := l.spring
  have hq := l.fourth
  unfold energy
  positivity

theorem secant_work (s t : ℝ) :
    l.secant s t * (t-s) = l.energy t - l.energy s := by
  unfold energy secant
  ring

theorem tangent (s : ℝ) : l.secant s s = l.k*s + l.q*s^3 := by
  unfold secant
  ring

theorem secant_mono (s : ℝ) : Monotone (l.secant s) := by
  intro x y h
  have hq : 0 ≤ (s+(x+y)/2)^2 + (x+y)^2/2 + (x-y)^2/4 := by positivity
  have he : l.secant s y - l.secant s x =
      (y-x)*(l.k/2+l.q/4*((s+(x+y)/2)^2 + (x+y)^2/2 + (x-y)^2/4)) := by
    unfold secant
    ring
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg (sub_nonneg.mpr h)
    (add_nonneg (div_nonneg l.spring (by norm_num)) (mul_nonneg
      (div_nonneg l.fourth (by norm_num)) hq)) : 0 ≤ l.secant s y - l.secant s x)

theorem load_anti : Antitone l.load := fun _ _ h =>
  mul_le_mul_of_nonneg_left (push_mono (sub_le_sub_left h l.wind)) l.aperture

theorem force_mono {h : ℝ} (hh : 0 < h) (s : ℝ) : Monotone (l.force h s) := by
  intro x y he
  exact sub_le_sub (add_le_add (l.secant_mono s (add_le_add_left
    (mul_le_mul_of_nonneg_left he hh.le) s)) (mul_le_mul_of_nonneg_left he l.passive))
    (l.load_anti he)

theorem force_cont (h s : ℝ) : Continuous (l.force h s) := by
  have hc : Continuous l.load := continuous_const.mul
    (push_continuous.comp (continuous_const.sub continuous_id))
  unfold force secant
  fun_prop

theorem flux (h s w : ℝ) :
    l.energy (s+h*w) - l.energy s + h*l.visc w =
      h*(l.force h s w * w + l.load w * w) := by
  rw [← l.secant_work]
  unfold visc force
  ring

theorem shock_nonneg (w : ℝ) : 0 ≤ l.shock w :=
  mul_nonneg l.aperture (heat_nonneg _)

theorem visc_nonneg (w : ℝ) : 0 ≤ l.visc w := mul_nonneg l.passive (sq_nonneg _)

def potential (h s w : ℝ) := ∫ r in (0:ℝ)..w, l.force h s r

theorem potential_rate (h s w : ℝ) :
    HasDerivAt (l.potential h s) (l.force h s w) w := by
  have hc := l.force_cont h s
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

end Law

def shearLaw (μ : ℝ) (hp : 0 ≤ μ) : Law :=
  ⟨2*μ,4*μ/3,0,0,0,.solid,by positivity,by positivity,le_rfl,le_rfl⟩

theorem shear_exact {μ : ℝ} (hp : 0 ≤ μ) (s : ℝ) :
    (shearLaw μ hp).energy s = μ * FreeBoundary.elastic (FreeBoundary.simpleShear s) := by
  rw [FreeBoundary.shear_value]
  simp only [shearLaw,Law.energy]
  ring

end Kasumi.Reaction
end
#print axioms Kasumi.Reaction.Law.energy_nonneg
#print axioms Kasumi.Reaction.Law.secant_work
#print axioms Kasumi.Reaction.Law.tangent
#print axioms Kasumi.Reaction.Law.secant_mono
#print axioms Kasumi.Reaction.Law.load_anti
#print axioms Kasumi.Reaction.Law.force_mono
#print axioms Kasumi.Reaction.Law.force_cont
#print axioms Kasumi.Reaction.Law.flux
#print axioms Kasumi.Reaction.Law.shock_nonneg
#print axioms Kasumi.Reaction.Law.visc_nonneg
#print axioms Kasumi.Reaction.Law.potential_rate
#print axioms Kasumi.Reaction.shear_exact
