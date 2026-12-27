import FanLimitZ
import FanFiniteProbe

/-! A single point on each tile attains exactly the same joint minimax radius as the entire z-velocity field, including all phases, all positions and all later times, for pointwise absolute noise. -/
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

variable (i : I) (ξ : ℝ) (hu : u ∈ times a) (ha : α ≠ 0)
variable {ε K : ℝ} (hε : 0 ≤ ε)

local notation "copiesOf" => BuriedFV.replicate
open BuriedFV (copies)

def finiteRisk (a : Range) (H : List ℝ) (N : ℕ) (u ε K : ℝ)
    (E : (Fin N → ℝ) → Components) :=
  ∀ T : Train a, T.points.length=N → ∀ v : Fin N → ℝ,
    finiteFit D B z α i ξ T u ε v → Within K (actual D B z α L hL T σ H) (E v)

def firstFrame (a : Range) (N : ℕ) (u : ℝ) (W : MovieZ) :=
  collectRight a N D ξ u (W i z u)

include hu
theorem finite_to_movie {E : (Fin N → ℝ) → Components}
    (hv : finiteRisk D B z α L hL σ i ξ a H N u ε K E) :
    movieRisk D B z α L hL σ ξ a H N u ε K (fun W => E (firstFrame D z i ξ a N u W)) :=
  fun T hn W h => hv T hn (firstFrame D z i ξ a N u W)
    (fun _ => h i z u (left_mem_Icc.mpr hu.2) _)

include hs ha hε
theorem finite_upper (N : ℕ) :
    finiteRisk D B z α L hL σ i ξ a H N u ε (radiusZ a N α u H.sum ε)
      (finiteEstimate z α L σ a H u ε) :=
  fun T hn _ h => (finite_error T D B z α L hL σ hs i ξ hu ha hε hn h).1

theorem finite_minimax (N : ℕ) (K : ℝ) :
    (∃ E, finiteRisk D B z α L hL σ i ξ a H N u ε K E) ↔ radiusZ a N α u H.sum ε ≤ K := by
  refine ⟨fun ⟨_,h⟩ => movie_lower D B z α L hL σ hs ξ hu ha hε
    (finite_to_movie D B z α L hL σ i ξ hu h),?_⟩
  exact fun hk => ⟨_,fun T hn W h => looser
    (finite_upper D B z α L hL σ hs i ξ hu ha hε N T hn W h) hk⟩

theorem movie_minimax (N : ℕ) (K : ℝ) :
    (∃ E, movieRisk D B z α L hL σ ξ a H N u ε K E) ↔ radiusZ a N α u H.sum ε ≤ K := by
  refine ⟨fun ⟨_,h⟩ => movie_lower D B z α L hL σ hs ξ hu ha hε h,fun hk => ?_⟩
  obtain ⟨E,hE⟩ := (finite_minimax D B z α L hL σ hs 1 ξ hu ha hε N K).mpr hk
  exact ⟨_,finite_to_movie D B z α L hL σ 1 ξ hu hE⟩

theorem sufficient_points (N : ℕ) (K : ℝ) :
    (∃ E, movieRisk D B z α L hL σ ξ a H N u ε K E) ↔
    (∃ E, finiteRisk D B z α L hL σ i ξ a H N u ε K E) := by
  rw [movie_minimax D B z α L hL σ hs ξ hu ha hε,
    finite_minimax D B z α L hL σ hs i ξ hu ha hε]

end Kasumi.Fan
#print axioms Kasumi.Fan.finite_to_movie
#print axioms Kasumi.Fan.finite_upper
#print axioms Kasumi.Fan.finite_minimax
#print axioms Kasumi.Fan.movie_minimax
#print axioms Kasumi.Fan.sufficient_points
