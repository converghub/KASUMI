import FanGrid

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

open Buried (Train testSum)
open BuriedWeak (times Index site finish boundary ok)
open BuriedFV (lower_admits upper_admits)
variable {a : Range} {p q x t : ℝ} (hp : Admits a p) (hq : Admits a q) (hle : p ≤ q)
  (ht : t ∈ times a)

variable {η y : ℝ} (he : 0 ≤ η)

open BuriedFV (Components Within closeSum)
variable {N : ℕ} (T : Train a) (Y : ℕ → ℝ)
variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (σ : Policy)
variable {u : ℝ} {H : List ℝ} (hs : Schedule a 0 H)

include hs
theorem level_closes (u η : ℝ) :
    closeSum (levelEstimate a α L σ H T.points.length u η Y) = computed D B z α L hL T σ H :=
  sensor_closure D B z α L hL T σ hs _

include he
omit hs in
theorem radius_limit (a : Range) (N : ℕ) (ht : 0 ≤ t) :
    radiusU a N t η Y ≤ fixedRadius a N t η := by
  have hf : (∑ k : Fin N, localWidth a η Y k.val) ≤ ∑ _k : Fin N, widthU a η :=
    Finset.sum_le_sum fun k _ => interval_size he a (Y k.val)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hf
  rw [radiusU,fixedRadius,mul_assoc (2*t)]
  exact mul_le_mul_of_nonneg_left hf (by positivity)

theorem levels_bound (hu : 0 ≤ u) (hh : levelsFit a T η Y) :
    Within (radiusU a T.points.length H.sum η Y) (actual D B z α L hL T σ H)
      (levelEstimate a α L σ H T.points.length u η Y) := by
  have hh' := grid_gap hu (fun k : Index T => ok T k)
    (fun k : Index T => mid_valid he a (Y k.val))
  have hl := Buried.lag_pos a hu
  have hv := Finset.sum_le_sum (s:=Finset.univ) fun k _ => center_bound (hh k)
  rw [←Finset.sum_div] at hv
  have hb := hh'.trans (mul_le_mul_of_nonneg_left hv (by positivity))
  have hk := estimate_stable (a:=a) α L σ T.points.length hu (end_time hs).1 hb
  rw [←to_grid,estimate_expected D B z α L hL T σ hs hu] at hk
  have hd (u' : ℝ) : shockSlope a u H.sum*(4*lag a u*(u'/2))=2*H.sum*u' := by
    rw [shockSlope]
    field_simp
    ring
  rw [hd] at hk
  exact hk

theorem uniform_levels_bound (hu : 0 ≤ u) (hh : levelsFit a T η Y) :
    Within (fixedRadius a T.points.length H.sum η) (actual D B z α L hL T σ H)
      (levelEstimate a α L σ H T.points.length u η Y) :=
  looser (levels_bound he T Y D B z α L hL σ hs hu hh)
    (radius_limit he Y a T.points.length (end_time hs).1)

end Kasumi.Fan
#print axioms Kasumi.Fan.level_closes
#print axioms Kasumi.Fan.radius_limit
#print axioms Kasumi.Fan.levels_bound
#print axioms Kasumi.Fan.uniform_levels_bound
