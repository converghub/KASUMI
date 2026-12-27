import FanVolume
import FanSurface
import FanPressure

noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord
open intervalIntegral
def integrated (c d t : ℝ) := c*t+d*log (span t)
def whole (t : ℝ) (F : ℝ → ℝ → ℝ) := ∫ y in (0:ℝ)..t, (F 1 y+F (-1) y)

variable {t : ℝ}
theorem log_change (ht : 0 ≤ t) : HasDerivAt (fun t => log (span t)) (thin t) t := by
  have hh : HasDerivAt span 1 t := (hasDerivAt_id' t).const_add 1
  rw [density_thin ht]
  simpa [one_div,span] using hh.log (span_pos ht).ne'

theorem weighted {u : ℝ → ℝ} (ht : 0 ≤ t) (c d : ℝ)
    (hu : ∀ y ∈ Icc 0 t, u y = c+d*thin y) :
    (∫ y in (0:ℝ)..t, u y)=integrated c d t := by
  have h₁ (y : ℝ) (hy : y ∈ uIcc (0:ℝ) t) :
      HasDerivAt (integrated c d) (u y) y := by
    rw [uIcc_of_le ht] at hy
    rw [hu y hy]
    simpa [integrated] using (((hasDerivAt_id' y).const_mul c).add ((log_change hy.1).const_mul d))
  have h₂ : ContinuousOn u (uIcc 0 t) := by
    have hc : ContinuousOn (fun y => c+d*thin y) (uIcc 0 t) := by
      intro y hy
      rw [uIcc_of_le ht] at hy
      exact (((Buried.density_change hy.1).const_mul d).const_add c).continuousAt.continuousWithinAt
    apply hc.congr
    rw [uIcc_of_le ht]
    exact hu
  rw [integral_eq_sub_of_hasDerivAt h₁ h₂.intervalIntegrable]
  simp [integrated,span]

theorem integral_whole (ht : 0 ≤ t) (c d : ℝ) (u : ℝ → ℝ → ℝ)
    (hu : ∀ r, r^2=1 → ∀ y ∈ Icc 0 t, u r y=c+d*thin y) :
    whole t u = integrated (2*c) (2*d) t := by
  apply weighted ht
  intro y hy
  rw [hu 1 (by norm_num) y hy,hu (-1) (by norm_num) y hy]
  ring

def excess (a : Range) (p : ℝ) := 1+(p+3)*window a-(p+1)/2

theorem pressure_split (a : Range) (p : ℝ) (ht : 0 ≤ t) :
    thin t*pressureVolume a p t=(p+1)/2+excess a p*thin t := by
  unfold pressureVolume excess lag outer
  linear_combination (p+1)/2*reciprocal ht

theorem excess_neg {a : Range} {p : ℝ} (h : Admits a p) : excess a p < 0 := by
  have he := (Buried.inside h 0).2
  simp only [lag,zero_div,add_zero] at he
  have hh := mul_le_mul_of_nonneg_left (Buried.extent h).2 (sub_pos.mpr (strong h)).le
  unfold excess
  linarith only [hh,he,strong h]

end Kasumi.Fan
#print axioms Kasumi.Fan.log_change
#print axioms Kasumi.Fan.weighted
#print axioms Kasumi.Fan.integral_whole
#print axioms Kasumi.Fan.pressure_split
#print axioms Kasumi.Fan.excess_neg
