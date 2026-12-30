import ImpactArcProfileGridError

/-! Separate the two endpoint choices in the logarithm and root means. Error
bounds apply to each endpoint regardless of which side the caller uses. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

def chooseTail (u : Bool) (n : ℕ) := if u then tail n else 0

def rootSide (u : Bool) (n : ℕ) := moments h n + chooseTail u n

def logSide (u : Bool) (S : ℤ) (t w : ℝ) (n : ℕ) := gridMean u S t w n + chooseTail u n

variable (u : Bool) (n : ℕ)

theorem tail_side {q z x e : ℝ} (hq : q ∈ Icc z (z+tail n))
    (he : |x-z| ≤ e) : |q-(x+chooseTail u n)| ≤ tail n + e := by
  obtain ⟨h₁,h₂⟩ := hq
  obtain ⟨ha,hb⟩ := abs_le.mp he
  rw [abs_le,chooseTail]
  split <;> constructor <;> linarith

theorem root_side :
    |mean root-rootSide u n| ≤ tail n := by
  simpa only [rootSide,add_zero] using tail_side u n (root_bounds n)
    (show |moments h n-moments h n| ≤ 0 by simp)

theorem log_side (p : Shape) {R t w : ℝ} {S : ℤ} (hR : 0 < R) (hS : 0 < S)
    (he : 1+(S:ℝ)*(|t-alpha p R| + |w-beta p R|) ≤ S/2) :
    |mean (kernel (alpha p R) (beta p R))-logSide u S t w n| ≤
      tail n + ((n+2:ℝ)/(S:ℝ) + 2*(|t-alpha p R| + |w-beta p R|)) :=
  tail_side u n (kernel_bounds p hR n)
    (parametric_gap u n hS (coeff_admissible p hR) he)

theorem log_enclosure (p : Shape) {R l h t w : ℝ} {S : ℤ} (hR : 0 < R) (hS : 0 < S)
    (ha : Covers false l (alpha p R)) (hb : Covers false t (beta p R))
    (hu : Covers true h (alpha p R)) (hv : Covers true w (beta p R)) :
    mean (kernel (alpha p R) (beta p R)) ∈
      Icc (logSide false S l t n) (logSide true S h w n) := by
  simpa only [logSide,chooseTail,if_true,Bool.false_eq_true,if_false,add_zero] using
    grid_kernel hS p hR ha hb hu hv n

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.tail_side
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.root_side
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.log_side
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.log_enclosure
