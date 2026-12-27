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

abbrev MovieZ := I → ℝ → ℝ → ℝ → ℝ
def movie : MovieZ := fun i z => laboratoryZ D B z α i T ξ
def movieFit (u ε : ℝ) (W : MovieZ) :=
  ∀ i z, ∀ t ∈ Icc u (window a), surveyedZ T D B z α i ξ ε t (W i z t)

def upperZ (a : Range) (α u ε : ℝ) := capU a (noiseZ a α u ε)
theorem upper_valid (a : Range) (α u ε : ℝ) : Admits a (upperZ a α u ε) := cap_valid ..

def ambiguousMovie (a : Range) (N : ℕ) (u ε : ℝ) : MovieZ :=
  fun i z t X => (movie (copiesOf N (lower_admits a)) D B α ξ i z t X+
    movie (copiesOf N (upper_valid a α u ε)) D B α ξ i z t X)/2

theorem thin_order {u t : ℝ} (h : u ≤ t) : thin t ≤ thin u :=
  inv_anti₀ (lt_max_of_lt_left (by norm_num : (0:ℝ) < 1/2))
    (max_le_max le_rfl (add_le_add_left h _))

include hu ha hε
theorem contrast_noise (N : ℕ) (t : ℝ) (h : t ∈ Icc u (window a)) (X : ℝ) :
    |movie (copiesOf N (upper_valid a α u ε)) D B α ξ i z t X-
      movie (copiesOf N (lower_admits a)) D B α ξ i z t X| ≤ 2*ε := by
  have hp := upper_valid a α u ε
  have he := noiseZ_nonneg α hε a u
  have ht : t ∈ times a := ⟨hu.1.trans h.1,h.2⟩
  apply (reference_contrast hp ht D B z α i ξ N X).trans
  have hd := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (thin_order h.1) (abs_nonneg α))
      (lever_pos (lower_admits a)).le)
    (sub_nonneg.mpr (up_order (lower_admits a) hp hp.1))
  apply hd.trans
  have hh : upstream (upperZ a α u ε)-upstream a.lo ≤ 2*noiseZ a α u ε := by
    rw [upperZ,cap_value he]
    linarith only [min_le_right (upstream a.hi) (upstream a.lo+2*noiseZ a α u ε)]
  rw [←amplitude_abs]
  apply (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_eq
  rw [noiseZ,mul_left_comm,mul_div_cancel₀ _ (abs_ne_zero.mpr (amplitude_ne α ha a u))]

theorem compatible_pair (N : ℕ) :
    movieFit (copiesOf N (lower_admits a)) D B α ξ u ε (ambiguousMovie D B α ξ a N u ε) ∧
    movieFit (copiesOf N (upper_valid a α u ε)) D B α ξ u ε (ambiguousMovie D B α ξ a N u ε) := by
  have half (x y : ℝ) (h : |y-x| ≤ 2*ε) :
      |(x+y)/2-x| ≤ ε ∧ |(x+y)/2-y| ≤ ε := by
    rw [abs_le] at h
    rw [abs_le,abs_le]
    constructor <;> constructor <;> linarith only [h.1,h.2]
  exact ⟨fun j z t h X => (half _ _ (contrast_noise D B z α j ξ hu ha hε N t h X)).1,
    fun j z t h X => (half _ _ (contrast_noise D B z α j ξ hu ha hε N t h X)).2⟩

end Kasumi.Fan
#print axioms Kasumi.Fan.upper_valid
#print axioms Kasumi.Fan.thin_order
#print axioms Kasumi.Fan.contrast_noise
#print axioms Kasumi.Fan.compatible_pair
