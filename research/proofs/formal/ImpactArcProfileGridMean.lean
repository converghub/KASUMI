import ImpactArcProfileGrid

/-! The integer recurrence encloses the log mean. The two evaluations may use
different enclosures of both parameters, and any common positive integer scale. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

def denom (n : ℕ) : ℤ := ((n:ℤ)+1)*(2*(n+1)+1)*4^(n+1)

def gridMean (u : Bool) (S : ℤ) (a b : ℝ) (n : ℕ) : ℝ :=
  ((∑ j ∈ Finset.range n, divide u (gridD u S (gridCoeff u S a b) j) (denom j) : ℤ):ℝ)/S

theorem denom_pos (n : ℕ) : 0 < denom n := by unfold denom; positivity

theorem weighted_slope (c : ℕ → ℝ) (s : ℝ) (n : ℕ) :
    s * dc c n / (denom n : ℝ) = s * (c n * weight n) := by
  unfold denom dc weight
  push_cast
  field_simp
  ring

variable {S : ℤ} (hS : 0 < S)
include hS

theorem truncated {u : Bool} {a b t w : ℝ} (ha : Covers u t a)
    (hb : Covers u w b) (n : ℕ) :
    Covers u (gridMean u S t w n) (moments (logCoeff (coeff a b)) n) := by
  have hs : (0:ℝ) < S := by exact_mod_cast hS
  rw [gridMean,Int.cast_sum]
  suffices covers :
      Covers u (∑ j ∈ Finset.range n,
        (divide u (gridD u S (gridCoeff u S t w) j) (denom j) : ℝ))
        ((S:ℝ)*moments (logCoeff (coeff a b)) n) by
    simpa only [mul_div_cancel_left₀ _ hs.ne'] using positive_div covers hs.le
  rw [moments,Finset.mul_sum]
  apply sum_bounds
  intro j _
  rw [←weighted_slope]
  exact quotient (denom_pos j) (grid_slope hS (coarse hS ha hb) j)

theorem grid_kernel (p : Shape) {R l h t w : ℝ} (hR : 0 < R)
    (ha : Covers false l (alpha p R)) (hb : Covers false t (beta p R))
    (hu : Covers true h (alpha p R)) (hv : Covers true w (beta p R)) (n : ℕ) :
    mean (kernel (alpha p R) (beta p R)) ∈
      Icc (gridMean false S l t n) (gridMean true S h w n + tail n) := by
  obtain ⟨hl,hr⟩ := kernel_bounds p hR n
  exact ⟨le_trans (truncated hS ha hb n).2.2 hl,
    le_trans hr (add_le_add_right (truncated hS hu hv n).2.2 _)⟩

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.denom_pos
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.weighted_slope
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.truncated
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.grid_kernel
