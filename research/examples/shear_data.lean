import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.LinearCombination

/-! Transverse velocity and nominal tangential traction in material
coordinates. The stationary support receives drag momentum. -/
noncomputable section
namespace Kasumi.Antiplane
open Set

abbrev Field := ℝ → ℝ → ℝ
def decay (t : ℝ) := 1-t/2
def damping (t : ℝ) := 1/(2-t)
def trans (p : ℝ) := 2*p/(2+3*p)
def refl (p : ℝ) := 1-2*trans p

def A (f : ℝ → ℝ) (t X : ℝ) := f (t-4*X)
def B (p : ℝ) (f : ℝ → ℝ) (t X : ℝ) := f (-t-4*X) + refl p * f (t+4*X)
def vf (p : ℝ) (f : ℝ → ℝ) (t X : ℝ) := decay t * (A f t X + B p f t X)
def tf (p : ℝ) (f : ℝ → ℝ) (t X : ℝ) := decay t * (B p f t X - A f t X)
def vs (p : ℝ) (f : ℝ → ℝ) (t X : ℝ) := decay t * trans p * f (t-X)
def ts (p : ℝ) (f : ℝ → ℝ) (t X : ℝ) := -2 * vs p f t X

def initial (f : ℝ → ℝ) (X : ℝ) := 2*f (-4*X)
def Localized (f : ℝ → ℝ) := ∀ r : ℝ, r ≤ 0 ∨ 1 ≤ r → f r = 0
def unitPulse (r : ℝ) : ℝ := if r ∈ Icc (0:ℝ) 1 then 16*r^2*(1-r)^2 else 0

def energy (ρ G v τ : ℝ) := (ρ*v^2 + τ^2/G)/2
def drag (ρ t v : ℝ) := damping t * ρ * v^2
def relax (G t τ : ℝ) := damping t * τ^2/G
def slip (p u v : ℝ) := p*(u-v)^2

theorem decay_range {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    decay t ∈ Icc 0.5 1 ∧ damping t ∈ Icc 0.5 1 ∧ damping t * decay t = 1/2 := by
  have h : 0 < 2-t := by linarith only [ht.2]
  unfold decay damping
  refine ⟨⟨by linarith only [ht.2],by linarith only [ht.1]⟩,
    ⟨(le_div_iff₀ h).mpr (by linarith only [ht.1]),(div_le_iff₀ h).mpr
      (by linarith only [ht.2])⟩,?_⟩
  field_simp

theorem trans_range {p : ℝ} (hp : p ∈ Ioo 1 1.3) :
    trans p ∈ Ioo 0 0.5 ∧ refl p ∈ Ioo 0 1 ∧ 2*trans p = p*(2-3*trans p) := by
  have h : 0 < p := zero_lt_one.trans hp.1
  have he : trans p ∈ Ioo 0 0.5 :=
    ⟨by unfold trans; positivity,(div_lt_iff₀ (by positivity)).mpr (by linarith only [hp.2])⟩
  unfold refl
  refine ⟨he,⟨by linarith only [he.2],by linarith only [he.1]⟩,?_⟩
  unfold trans
  field_simp
  ring

end Kasumi.Antiplane
end
#print axioms Kasumi.Antiplane.decay_range
#print axioms Kasumi.Antiplane.trans_range
