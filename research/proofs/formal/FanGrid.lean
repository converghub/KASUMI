import FanInletBox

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

def gridPair (a : Range) (u : ℝ) (v : Fin N → ℝ) : Channels :=
  (4*lag a u*(∑ k, rate (v k)),4*lag a u*(∑ k, partner (v k)))

def levelsFit (a : Range) (T : Train a) (η : ℝ) (Y : ℕ → ℝ) :=
  ∀ k : Index T, fitsU a η (Y k.val) (T.points.get k)

def localWidth (a : Range) (η : ℝ) (Y : ℕ → ℝ) (k : ℕ) :=
  highU a η (Y k)-lowU a η (Y k)
def radiusU (a : Range) (N : ℕ) (t η : ℝ) (Y : ℕ → ℝ) :=
  2*t*∑ k : Fin N, localWidth a η Y k.val

def fixedRadius (a : Range) (N : ℕ) (t η : ℝ) :=
  2*t*N*widthU a η

def levelEstimate (a : Range) (α : ℝ) (L : I → ℝ) (σ : Policy)
    (H : List ℝ) (N : ℕ) (u η : ℝ) (Y : ℕ → ℝ) :=
  estimate a α L σ H N u (gridPair a u (fun k : Fin N => midU a η (Y k.val)))

theorem to_grid (u : ℝ) : expected T u = gridPair a u T.points.get := by
  rw [expected,gridPair,BuriedWeak.flat_sum,BuriedWeak.flat_sum]

theorem pressure_gap_order (hp : Admits a p) (hq : Admits a q) (hle : p ≤ q) :
    |rate p-rate q| + |partner p-partner q| = |p-q| := by
  obtain ⟨ha,hb⟩ := pair_order hp hq hle
  rw [abs_of_nonpos (sub_nonpos.mpr ha),abs_of_nonpos (sub_nonpos.mpr hb),
    abs_of_nonpos (sub_nonpos.mpr hle)]
  unfold partner
  ring

include hp hq in
theorem weight_gap :
    |rate p-rate q| + |partner p-partner q| = |p-q| := by
  rcases le_total p q with h|h
  · exact pressure_gap_order hp hq h
  rw [abs_sub_comm,abs_sub_comm (partner p),abs_sub_comm p]
  exact pressure_gap_order hq hp h

theorem grid_gap (hu : 0 ≤ u) {v w : Fin N → ℝ}
    (hv : ∀ k, Admits a (v k)) (hw : ∀ k, Admits a (w k)) :
    gap₁ (gridPair a u v) (gridPair a u w) ≤ 4*lag a u*(∑ k, |v k-w k|) := by
  have hl := Buried.lag_pos a hu
  simp only [gridPair,gap₁,←mul_sub,abs_mul,abs_of_pos (show 0 < 4*lag a u by positivity),
    ←mul_add,←Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (add_le_add (Finset.abs_sum_le_sum_abs ..) (Finset.abs_sum_le_sum_abs ..)).trans ?_
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => (weight_gap (hv k) (hw k)).le

end Kasumi.Fan
#print axioms Kasumi.Fan.to_grid
#print axioms Kasumi.Fan.pressure_gap_order
#print axioms Kasumi.Fan.weight_gap
#print axioms Kasumi.Fan.grid_gap
