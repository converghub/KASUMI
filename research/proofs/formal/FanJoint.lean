import FanAssembly

/-! Joint minimax theorem over arbitrary estimators of all six terms, with or without the noisy final pressure scan. A single noiseless snapshot of sufficient degree determines all terms. -/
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
open Buried (Gauge Train testSum measured transform)

open BuriedFV (quad Cell ConservesAverage)
open PhaseDrag (lap heat force)
open EulerRay (vel)
open PhaseAffine (dot)
variable {a : Range} {p t : ℝ}
variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I)

open BuriedFV (temperatureOf weight weight_pos col norm2 diss)

variable {x y δ c d : ℝ} {n : ℕ}

variable {H : List ℝ} {q r : Cell}

variable (T : Train a) (σ : Policy)

open BuriedFV (Components Within closeSum)
variable {N n : ℕ} {K ε u : ℝ} (hs : Schedule a 0 H)

open Buried (worstRadius effective)
def restore (z α : ℝ) (L : I → ℝ) (σ : Policy) (H : List ℝ)
    (s : Instant a) (R : History a n) (Q : ℝ) :=
  complete a α L σ H R.count (Buried.decode a s (fun k => if h : k ≤ n then
    R.powers z s 0 ⟨k,Nat.lt_succ_of_le h⟩ else 0) 1) Q

theorem restore_true (s : Instant a) (Q : ℝ) (hn : 1 ≤ n) :
    restore z α L σ H s (history D B α T n) Q =
      complete a α L σ H T.points.length (Buried.powers T.points 1) Q := by
  rw [restore,recover_first D B z α T hn s]
  rfl

include hs
theorem recovered (s : Instant a) (hn : 1 ≤ T.points.length) (hN : T.points.length ≤ n) :
    restore z α L σ H s (history D B α T n)
      (reconstruct z H.sum s (history D B α T n)) = actual D B z α L hL T σ H := by
  rw [restore_true D B z α L T σ _ _ (hn.trans hN),
    ←from_snapshot D B z α L hL H.sum (end_time hs) s hn hN,
    recover_terms D B z α L hL T σ hs]

variable (ha : a.lo < a.hi) (hN : 2 ≤ N)
include ha hN
theorem joint_minimax (K : ℝ) :
    (∃ E : History a (N-1) → Components, ∀ T : Train a, T.points.length=N →
      Within K (actual D B z α L hL T σ H) (E (history D B α T (N-1)))) ↔
      worstRadius a N H.sum ≤ K := by
  rw [←minimax D B z α L hL _ ha hN (end_time hs)]
  constructor
  · rintro ⟨E,hE⟩
    exact ⟨fun x => (E x).shock,fun S hS => (hE S hS).shock⟩
  rintro ⟨E,hE⟩
  let s : Instant a := ⟨0,le_rfl,(window_pos a).le⟩
  refine ⟨fun x => restore z α L σ H s x (E x),fun S hS => ?_⟩
  dsimp only
  rw [restore_true D B z α L S σ s _ (by omega : 1 ≤ N-1),
    transfer D B z α L hL S σ hs]
  exact hE S hS

theorem joint_minimax_noise (hu : 0 ≤ u) (he : 0 ≤ ε) (K : ℝ) :
    (∃ E : History a (N-1) → ℝ → Components, ∀ T : Train a, T.points.length=N →
      ∀ y : ℝ, |scan D B z α T u N-y| ≤ ε →
        Within K (actual D B z α L hL T σ H) (E (history D B α T (N-1)) y)) ↔
      worstRadius (effective a u N ε hu he) N H.sum ≤ K := by
  rw [←minimax_noise D B z α L hL _ ha hN (end_time hs) hu he]
  constructor
  · rintro ⟨E,hE⟩
    exact ⟨fun x y => (E x y).shock,fun S hS y hy => (hE S hS y hy).shock⟩
  rintro ⟨E,hE⟩
  let s : Instant a := ⟨0,le_rfl,(window_pos a).le⟩
  refine ⟨fun x y => restore z α L σ H s x (E x y),fun S hS y hy => ?_⟩
  dsimp only
  rw [restore_true D B z α L S σ s _ (by omega : 1 ≤ N-1),
    transfer D B z α L hL S σ hs]
  exact hE S hS y hy

end Kasumi.Fan
#print axioms Kasumi.Fan.restore_true
#print axioms Kasumi.Fan.recovered
#print axioms Kasumi.Fan.joint_minimax
#print axioms Kasumi.Fan.joint_minimax_noise
