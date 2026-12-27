import FanReceiverProof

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

def finiteY {N : ℕ} (z : Fin N → ℝ) (k : ℕ) := if h : k < N then z ⟨k,h⟩ else 0

def collectRight (a : Range) (N : ℕ) (D ξ u : ℝ) (W : ℝ → ℝ) : Fin N → ℝ :=
  fun k => W (probePoint a D ξ u k.val 1)

def finiteEstimate (a : Range) (H : List ℝ) (u ε : ℝ) (y : Fin N → ℝ) :=
  levelEstimate a α L σ H N u (noiseZ a α u ε)
    (fun k => (finiteY y k-z*thin u)/amplitudeZ a α u)

theorem level_ext {Y Y' : ℕ → ℝ} (h : ∀ k : Fin N, Y k.val=Y' k.val)
    (a : Range) (H : List ℝ) (u ε : ℝ) :
    levelEstimate a α L σ H N u ε Y=levelEstimate a α L σ H N u ε Y' := by
  have he : (fun k : Fin N => midU a ε (Y k.val))=fun k => midU a ε (Y' k.val) :=
    funext fun k => congrArg (midU a ε) (h k)
  rw [levelEstimate,levelEstimate,he]

theorem finite_law (a : Range) (N : ℕ) (H : List ℝ) (u ε : ℝ) (W : ℝ → ℝ) :
    finiteEstimate z α L σ a H u ε (collectRight a N D ξ u W) =
      rightEstimate D z α L σ ξ a N H u ε W := by
  apply level_ext
  intro k
  simp only [finiteY,dif_pos k.isLt,collectRight,rightReading]

def finiteFit (T : Train a) (u ε : ℝ) (y : Fin N → ℝ) :=
  ∀ k : Fin N, let X := probePoint a D ξ u k.val 1
    |y k-laboratoryZ D B z α i T ξ u X| ≤ ε

include hu ha
theorem finite_fit {y : Fin N → ℝ} (hn : T.points.length=N)
    (hh : finiteFit D B z α i ξ T u ε y) :
    levelsFit a T (noiseZ a α u ε)
      (fun k => (finiteY y k-z*thin u)/amplitudeZ a α u) := by
  subst N
  intro k
  have he := hh k
  dsimp only at he
  rw [probe_formula T D B z α i ξ hu k 1 (by norm_num),one_mul] at he
  refine ⟨ok T k,?_⟩
  simp only [finiteY,dif_pos k.isLt]
  rw [div_sub' (amplitude_ne α ha a u),abs_div,noiseZ,
    div_le_div_iff_of_pos_right (abs_pos.mpr (amplitude_ne α ha a u))]
  ring_nf at he ⊢
  exact he

include hs hε
theorem finite_error {y : Fin N → ℝ} (hn : T.points.length=N)
    (hh : finiteFit D B z α i ξ T u ε y) :
    Within (radiusZ a N α u H.sum ε) (actual D B z α L hL T σ H)
        (finiteEstimate z α L σ a H u ε y) ∧
    closeSum (finiteEstimate z α L σ a H u ε y)=computed D B z α L hL T σ H := by
  have hv := finite_fit T D B z α i ξ hu ha hn hh
  subst N
  exact ⟨uniform_levels_bound (noiseZ_nonneg α hε a u) T _ D B z α L hL σ hs hu.1 hv,
    level_closes T _ D B z α L hL σ hs _ _⟩

end Kasumi.Fan
#print axioms Kasumi.Fan.level_ext
#print axioms Kasumi.Fan.finite_law
#print axioms Kasumi.Fan.finite_fit
#print axioms Kasumi.Fan.finite_error
