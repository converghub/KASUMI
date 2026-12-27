import FanEnvelope
import FanPosterior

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

def amplitudeZ (a : Range) (α u : ℝ) := α*thin u*lever a a.lo
def noiseZ (a : Range) (α u ε : ℝ) := ε/|amplitudeZ a α u|
def radiusZ (a : Range) (N : ℕ) (α u t ε : ℝ) := fixedRadius a N t (noiseZ a α u ε)
def rightReading (a : Range) (D z α ξ u : ℝ) (Y : ℝ → ℝ) (k : ℕ) :=
  (Y (probePoint a D ξ u k 1)-z*thin u)/amplitudeZ a α u
def bothReadings (a : Range) (D α ξ u : ℝ) (Y : ℝ → ℝ) (k : ℕ) :=
  (Y (probePoint a D ξ u k 1)-Y (probePoint a D ξ u k (-1)))/(2*amplitudeZ a α u)

def rightOnly (ε u : ℝ) (W : ℝ → ℝ) :=
  ∀ k : Index T, let X := probePoint a D ξ u k.val 1
    |W X-laboratoryZ D B z α i T ξ u X| ≤ ε

def twoSides (ε u : ℝ) (W : ℝ → ℝ) :=
  ∀ k : Index T, ∀ r : ℝ, r^2=1 → let X := probePoint a D ξ u k.val r
    |W X-laboratoryZ D B z α i T ξ u X| ≤ ε

def surveyedZ (ε u : ℝ) (W : ℝ → ℝ) :=
  ∀ X : ℝ, |W X-laboratoryZ D B z α i T ξ u X| ≤ ε

theorem amplitude_abs (a : Range) (u : ℝ) :
    |amplitudeZ a α u|=|α| * thin u * lever a a.lo := by
  rw [amplitudeZ,abs_mul,abs_mul,abs_of_pos (thin_pos u),abs_of_pos (lever_pos (lower_admits a))]

include hε in
theorem noiseZ_nonneg (a : Range) (u : ℝ) : 0 ≤ noiseZ a α u ε :=
  div_nonneg hε (abs_nonneg _)

include ha in
theorem amplitude_ne (a : Range) (u : ℝ) : amplitudeZ a α u ≠ 0 :=
  mul_ne_zero (mul_ne_zero ha (thin_pos u).ne') (lever_pos (lower_admits a)).ne'

include hu
theorem probe_formula (k : Index T) (r : ℝ) (hr : r^2=1) :
    laboratoryZ D B z α i T ξ u (probePoint a D ξ u k.val r) =
      z*thin u+r*amplitudeZ a α u*upstream (T.points.get k) := by
  rw [station_value hu D B z α r hr i T ξ k,markerZ,amplitudeZ]
  ring

include ha
theorem normalized_right (W : ℝ → ℝ) :
    rightOnly T D B z α i ξ ε u W ↔
      levelsFit a T (noiseZ a α u ε) (rightReading a D z α ξ u W) := by
  apply forall_congr'
  intro k
  simp only [fitsU,rightReading,probe_formula T D B z α i ξ hu k 1 (by norm_num),one_mul,
    noiseZ,true_and,(show Admits a (T.points.get k) from ok T k)]
  have hh := amplitude_ne α ha a u
  rw [div_sub' hh,abs_div,div_le_div_iff_of_pos_right (abs_pos.mpr hh)]
  ring_nf

theorem normalized_both {W : ℝ → ℝ} (h : twoSides T D B z α i ξ ε u W) :
    levelsFit a T (noiseZ a α u ε) (bothReadings a D α ξ u W) := by
  intro k
  refine ⟨ok T k,?_⟩
  have hl := h k (-1) (by norm_num)
  have hr := h k 1 (by norm_num)
  dsimp only at hl hr
  rw [probe_formula T D B z α i ξ hu k (-1) (by norm_num)] at hl
  rw [probe_formula T D B z α i ξ hu k 1 (by norm_num)] at hr
  have ha' := amplitude_ne α ha a u
  rw [bothReadings,div_sub' (mul_ne_zero (by norm_num) ha'),abs_div,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),noiseZ,←div_div,
    div_le_div_iff_of_pos_right (abs_pos.mpr ha'),div_le_iff₀ (by norm_num : (0:ℝ)<2),abs_le]
  rw [abs_le] at hl hr
  constructor <;> linarith only [hl.1,hl.2,hr.1,hr.2]

end Kasumi.Fan
#print axioms Kasumi.Fan.amplitude_abs
#print axioms Kasumi.Fan.noiseZ_nonneg
#print axioms Kasumi.Fan.amplitude_ne
#print axioms Kasumi.Fan.probe_formula
#print axioms Kasumi.Fan.normalized_right
#print axioms Kasumi.Fan.normalized_both
