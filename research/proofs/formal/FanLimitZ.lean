import FanMovie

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

def movieRisk (a : Range) (H : List ℝ) (N : ℕ) (u ε K : ℝ) (E : MovieZ → Components) :=
  ∀ T : Train a, T.points.length=N → ∀ W : MovieZ,
    movieFit T D B α ξ u ε W → Within K (actual D B z α L hL T σ H) (E W)

def sideRisk (a : Range) (H : List ℝ) (N : ℕ) (u ε K : ℝ) (E : (ℝ → ℝ) → Components) :=
  ∀ T : Train a, T.points.length=N → ∀ W : ℝ → ℝ,
    twoSides T D B z α i ξ ε u W → Within K (actual D B z α L hL T σ H) (E W)

include hu
theorem side_to_movie {E : (ℝ → ℝ) → Components}
    (hv : sideRisk D B z α L hL σ i ξ a H N u ε K E) :
    movieRisk D B z α L hL σ ξ a H N u ε K (fun W => E (W i z u)) :=
  fun T hn W h => hv T hn (W i z u) (fun _ _ _ => h i z u (left_mem_Icc.mpr hu.2) _)

include hs ha hε
theorem movie_lower {E : MovieZ → Components} (hv : movieRisk D B z α L hL σ ξ a H N u ε K E) :
    radiusZ a N α u H.sum ε ≤ K := by
  have hp := upper_valid a α u ε
  obtain ⟨h₁,h₂⟩ := compatible_pair D B α ξ hu ha hε N
  have hl := (abs_le.mp (hv _ (copies N (lower_admits a)) _ h₁).space).2
  have hh := (abs_le.mp (hv _ (copies N hp) _ h₂).space).1
  simp only [actual,repeat_space D B z α L hL N (end_time hs).1,upperZ] at hl hh
  unfold radiusZ fixedRadius widthU
  linarith only [hl,hh]

theorem side_upper (N : ℕ) :
    sideRisk D B z α L hL σ i ξ a H N u ε (radiusZ a N α u H.sum ε)
      (bothEstimate D α L σ ξ a N H u ε) := by
  intro T hn W h
  subst N
  exact (two_sided_error T D B z α L hL σ hs i ξ hu ha hε W h).1

theorem side_minimax (N : ℕ) (K : ℝ) :
    (∃ E, sideRisk D B z α L hL σ i ξ a H N u ε K E) ↔ radiusZ a N α u H.sum ε ≤ K := by
  refine ⟨fun ⟨_,h⟩ => movie_lower D B z α L hL σ hs ξ hu ha hε
    (side_to_movie D B z α L hL σ i ξ hu h),?_⟩
  exact fun hk => ⟨_,fun T hn W h => looser
    (side_upper D B z α L hL σ hs i ξ hu ha hε N T hn W h) hk⟩

end Kasumi.Fan
#print axioms Kasumi.Fan.side_to_movie
#print axioms Kasumi.Fan.movie_lower
#print axioms Kasumi.Fan.side_upper
#print axioms Kasumi.Fan.side_minimax
