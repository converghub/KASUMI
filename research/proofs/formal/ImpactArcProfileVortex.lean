import ImpactArcProfileShape

/-! The implemented profile fixes the centre sound speed exactly. The vorticity
has two sign changes and a global maximum magnitude at the prescribed point. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable (p : Shape) (x : ℝ)

def shapeFactor :=
  (1 - K p^2*(x+1/2)^2) / (den p (x+1/2))^2

theorem smooth : ContDiff ℝ (⊤ : ℕ∞) (sound p) := by
  have hx : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t + 1/2) := contDiff_id.add contDiff_const
  exact contDiff_const.sub ((contDiff_const.mul hx).div
    (contDiff_const.add (contDiff_const.mul (hx.pow 2))) (fun t => (den_pos p _).ne'))

def profile : Profile where
  u := sound p
  smooth := (smooth p).of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  pos := sound_pos p

theorem slope : HasDerivAt (sound p) (-p.s * shapeFactor p x) x := by
  have h := (hasDerivAt_id' x).add_const (1/2)
  have hd := ((h.pow 2).const_mul (K p^2)).const_add 1
  have hq := ((h.const_mul p.s).div hd (den_pos p _).ne').const_sub 1
  apply hq.congr_deriv
  rw [shapeFactor,den]
  norm_num
  ring

theorem peak : sound p (-1/2) = 1 ∧ deriv (sound p) (-1/2) = -p.s := by
  rw [(slope p _).deriv]
  norm_num [sound,branch,shapeFactor,den]

theorem peak_bound : |shapeFactor p x| ≤ 1 := by
  have h := den_pos p (x+1/2)
  rw [shapeFactor,abs_div,abs_of_pos (sq_pos_of_pos h),div_le_one (sq_pos_of_pos h),den,abs_le]
  have hn : 0 ≤ K p^2 * (x+1/2)^2 := by positivity
  constructor <;> nlinarith only [hn,sq_nonneg (K p^2 * (x+1/2)^2)]

theorem roots : shapeFactor p x = 0 ↔ x = -1/2 - (K p)⁻¹ ∨ x = -1/2 + (K p)⁻¹ := by
  have hk := K_pos p
  rw [shapeFactor,div_eq_zero_iff,or_iff_left (sq_pos_of_pos (den_pos p _)).ne',
    show 1 - K p ^ 2 * (x+1/2)^2 = (1+K p*(x+1/2))*(1-K p*(x+1/2)) by ring,
    mul_eq_zero]
  constructor
  · rintro (h | h)
    · left
      field_simp
      linarith
    · right
      field_simp
      linarith
  · rintro (rfl | rfl)
    · left
      field_simp
      ring
    · right
      field_simp
      ring

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.smooth
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.slope
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.peak
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.peak_bound
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.roots
