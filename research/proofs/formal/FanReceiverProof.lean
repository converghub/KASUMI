import FanReadZ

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

def rightEstimate (a : Range) (N : ℕ) (H : List ℝ) (u ε : ℝ) (W : ℝ → ℝ) :=
  levelEstimate a α L σ H N u (noiseZ a α u ε) (rightReading a D z α ξ u W)
def bothEstimate (a : Range) (N : ℕ) (H : List ℝ) (u ε : ℝ) (W : ℝ → ℝ) :=
  levelEstimate a α L σ H N u (noiseZ a α u ε) (bothReadings a D α ξ u W)
def rightRadius (a : Range) (N : ℕ) (H : List ℝ) (u ε : ℝ) (W : ℝ → ℝ) :=
  radiusU a N H.sum (noiseZ a α u ε) (rightReading a D z α ξ u W)
def rightOK (a : Range) (N : ℕ) (u ε : ℝ) (W : ℝ → ℝ) :=
  readingsOK a N (noiseZ a α u ε) (rightReading a D z α ξ u W)

variable (W : ℝ → ℝ)
include hu ha hε
theorem right_feasible (N : ℕ) :
    (∃ T : Train a, T.points.length=N ∧ rightOnly T D B z α i ξ ε u W) ↔
      rightOK D z α ξ a N u ε W := by
  simp only [normalized_right _ D B z α i ξ hu ha W]
  exact realizable_iff (noiseZ_nonneg α hε a u) _

include hs
theorem right_optimal (N : ℕ) (h : rightOK D z α ξ a N u ε W) (K : ℝ) :
    (∃ E : Components, ∀ T : Train a, T.points.length=N → rightOnly T D B z α i ξ ε u W →
      Within K (actual D B z α L hL T σ H) E) ↔ rightRadius D z α ξ a N H u ε W ≤ K := by
  simp only [normalized_right _ D B z α i ξ hu ha W]
  exact posterior_sharp (noiseZ_nonneg α hε a u) _ D B z α L hL σ hs h K

theorem right_error (h : rightOnly T D B z α i ξ ε u W) :
    Within (rightRadius D z α ξ a T.points.length H u ε W)
      (actual D B z α L hL T σ H) (rightEstimate D z α L σ ξ a T.points.length H u ε W) ∧
    rightRadius D z α ξ a T.points.length H u ε W ≤ radiusZ a T.points.length α u H.sum ε ∧
    closeSum (rightEstimate D z α L σ ξ a T.points.length H u ε W) =
      computed D B z α L hL T σ H := by
  have he := noiseZ_nonneg α hε a u
  exact ⟨levels_bound he T _ D B z α L hL σ hs hu.1
    ((normalized_right T D B z α i ξ hu ha W).mp h),
    radius_limit he _ _ _ (end_time hs).1,level_closes T _ D B z α L hL σ hs _ _⟩

theorem two_sided_error (h : twoSides T D B z α i ξ ε u W) :
    Within (radiusZ a T.points.length α u H.sum ε)
      (actual D B z α L hL T σ H) (bothEstimate D α L σ ξ a T.points.length H u ε W) ∧
    closeSum (bothEstimate D α L σ ξ a T.points.length H u ε W) =
      computed D B z α L hL T σ H :=
  ⟨uniform_levels_bound (noiseZ_nonneg α hε a u) T _ D B z α L hL σ hs hu.1
     (normalized_both T D B z α i ξ hu ha h),level_closes T _ D B z α L hL σ hs _ _⟩

end Kasumi.Fan
#print axioms Kasumi.Fan.right_feasible
#print axioms Kasumi.Fan.right_optimal
#print axioms Kasumi.Fan.right_error
#print axioms Kasumi.Fan.two_sided_error
