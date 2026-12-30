import ImpactArcProfileAtan
import ImpactArcProfileMeans

/-! Uniform analytic errors. None of these constants depend on the shock Mach
number, curl, or variation. Rounding is handled separately. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable (p : Shape)

theorem K_large : 1+p.s^2 < 2*K p := by
  have ht : 0 < 2*p.ε := mul_pos (by norm_num) p.pos
  rw [K,←mul_div_assoc,lt_div_iff₀ ht]
  nlinarith only [mul_lt_mul_of_pos_left p.small (show 0 < 1+p.s^2 by positivity)]

theorem abs_s : |p.s| < K p := by
  nlinarith only [K_large p,sq_abs p.s,sq_nonneg (|p.s|-1)]

theorem small_factor : |factor p| < 1 := by
  have hk := K_pos p
  rw [factor,abs_div,abs_of_pos (by positivity : 0 < 2*K p ^ 2),div_lt_one (by positivity)]
  have h : 1 < 2*K p := by linarith [K_large p,sq_nonneg p.s]
  apply (abs_s p).trans
  nlinarith only [mul_lt_mul_of_pos_right h hk]

theorem unit_scale : 1 < scale p := by
  have hn := sq_lt_sq' (show -(2*K p) < 1+p.s^2 by linarith [K_pos p,sq_nonneg p.s]) (K_large p)
  nlinarith only [hn,scale_sq p,scale_pos p,sq_nonneg p.s,sq_nonneg (p.s^2)]

theorem attenuation : |factor p * (2*p.s/scale p)| < 1 := by
  have hk := K_pos p
  have hs := scale_pos p
  rw [factor,div_mul_div_comm,abs_div,abs_of_pos (by positivity : 0 < 2*K p^2*scale p),
    div_lt_one (by positivity),abs_of_nonneg (show 0 ≤ p.s * (2*p.s) by nlinarith [sq_nonneg p.s])]
  have hl := sq_lt_sq' (abs_lt.mp (abs_s p)).1 (abs_lt.mp (abs_s p)).2
  nlinarith only [hl,mul_lt_mul_of_pos_left (unit_scale p) (sq_pos_of_pos hk)]

theorem uniform_lower {R : ℝ} (hR : 0 < R) (n : ℕ) :
    |reading (lower R) (sound p) - lowerEstimate p R n| ≤ R*(R+1)*tail n := by
  refine (lower_error p hR n).trans ?_
  have ht : 0 < tail n := by unfold tail; positivity
  gcongr
  exact (small_factor p).le

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.K_large
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.abs_s
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.small_factor
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.unit_scale
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.attenuation
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.uniform_lower
