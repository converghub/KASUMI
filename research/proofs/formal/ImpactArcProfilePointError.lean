import ImpactArcProfileProjectError

/-! The actual projected endpoints lie inside the coefficient tolerance. This
discharges the perturbation condition even though K² was rounded first. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

def side (u : Bool) (z : Band) : ℝ := if u then z.hi else z.lo

theorem side_near {z : Band} {x e : ℝ} (hz : Near z x e) (u : Bool) :
    |side u z-x| ≤ e := by
  cases u
  · exact hz.1
  · exact hz.2

theorem grid_small (b : ℕ) : 1/(fixed b:ℝ) ≤ 1/8 := by
  rw [fixed_exp]
  apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := b)]

theorem grid_reserve (b : ℕ) :
    16*(1/(fixed b:ℝ))+16*(1/(fixed b:ℝ)) ≤ 1/(480*2^b:ℝ) := by
  rw [fixed_exp,mul_one_div,←add_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [show (0:ℝ) ≤ 2^b by positivity]

variable (p : Shape) {R N : ℝ} (hR : 0 < R) (hN : 1 < N) (b : ℕ)

include hN

theorem K2_near (R : ℝ) :
    Near (pointRun p R N b).k2 (K p^2) (1/(fixed b:ℝ)) := by
  rw [point_square p R hN b]
  exact exact_grid_near _ _

theorem K2_safe (R : ℝ) : 1/8 ≤ (pointRun p R N b).k2.lo := by
  have hh := (abs_le.mp ((K2_near p hN b R).1.trans (grid_small b))).1
  have hp : 1/2 < K p := by linarith [K_large p,sq_nonneg p.s]
  nlinarith only [hp,hh]

include hR

theorem alpha_near :
    Near (pointRun p R N b).alpha (alpha p R) (16*(1/(fixed b:ℝ))) := by
  rw [point_alpha]
  exact projection_near (sq_nonneg _) (square_order p R hN b)
    (K2_safe p hN b R) (sq_nonneg R) (by nlinarith) (K2_near p hN b R)

theorem beta_near :
    Near (pointRun p R N b).beta (beta p R) (16*(1/(fixed b:ℝ))) := by
  rw [point_beta]
  exact projection_near (sq_nonneg _) (square_order p R hN b)
    (K2_safe p hN b R) hR.le (by nlinarith [sq_nonneg R]) (K2_near p hN b R)

theorem parameter_near (u v : Bool) :
    |side u (pointRun p R N b).alpha-alpha p R| +
    |side v (pointRun p R N b).beta-beta p R| ≤ 1/(480*2^b:ℝ) :=
  (add_le_add (side_near (alpha_near p hR hN b) u)
    (side_near (beta_near p hR hN b) v)).trans (grid_reserve b)

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.side_near
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.grid_small
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.grid_reserve
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.K2_near
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.K2_safe
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.alpha_near
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.beta_near
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.parameter_near
