import FanThermalLedger

/-! Every positive-duration first-iterate run has two opposite nonzero errors in total internal energy and a distinct phase state. Product tails give separate computable upper bounds, including for mixed stopping policies. -/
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

variable (hs : Schedule a 0 H) (hn : 0 < T.points.length) (hh : 0 < H.sum)

theorem mean_first (hs : Schedule a 0 H) :
    product (picardRule 1) meanScale 0 H=thin H.sum := by
  simp [first_product hs,span]

theorem shrink (ht : 0 < t) : thin t < 1 := by
  rw [density_thin ht.le,inv_lt_one₀ (by positivity)]
  linarith only [ht]

include hs
theorem first_exact :
    computed D B z α L hL T (picardRule 1) H=spatial D B z α L hL T H.sum := by
  rw [computed_formula _ _ _ _ _ _ _ _ hs,spatial_formula _ _ _ _ _ _ _ (end_time hs).1,
    mean_first hs]

theorem first_cancel :
    iterationError D B z α L hL T (picardRule 1) H= -temporalError D B z α L hL T H := by
  rw [iterationError,first_exact _ _ _ _ _ _ _ hs,temporalError]
  ring

theorem iteration_bound :
    |iterationError D B z α L hL T σ H| ≤ scaled α T*tails σ 0 H := by
  have hp : 0 ≤ scaled α T := mul_nonneg (by positivity) (multiplier_pos α a).le
  rw [iteration_error _ _ _ _ _ _ _ _ hs,abs_mul,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (product_error σ hs) hp

theorem temporal_bound :
    |temporalError D B z α L hL T H| ≤ scaled α T*tails (picardRule 1) 0 H := by
  simpa only [first_cancel D B z α L hL T hs,abs_neg] using
    iteration_bound D B z α L hL T (picardRule 1) hs

theorem total_sign :
    0 ≤ temporalError D B z α L hL T H+iterationError D B z α L hL T σ H := by
  have hp : 0 ≤ scaled α T := mul_nonneg (by positivity) (multiplier_pos α a).le
  have he := lower_product σ hs
  rw [mean_first hs] at he
  rw [temporal_error _ _ _ _ _ _ _ hs,iteration_error _ _ _ _ _ _ _ _ hs]
  linarith only [mul_le_mul_of_nonneg_left he hp]

include hn hh
theorem temporal_positive : 0 < temporalError D B z α L hL T H := by
  have he := strict_product hs hh
  rw [mean_first hs] at he
  rw [temporal_error _ _ _ _ _ _ _ hs]
  exact mul_pos (scaled_pos α T hn) (sub_pos.mpr he)

theorem spatial_negative : spatialError D B z α L hL T H.sum < -16*H.sum*T.points.length := by
  rw [spatial_error _ _ _ _ _ _ _ (end_time hs).1,←scaled_mean T hn]
  have hv := mul_pos (by positivity : 0 < H.sum*T.points.length)
    (sub_pos.mpr (strong (admissible_mean T hn)))
  have he := mul_neg_of_pos_of_neg (scaled_pos α T hn) (sub_neg.mpr (shrink hh))
  linarith only [he,hv]

theorem concealed_error :
    spatialError D B z α L hL T H.sum < -16*H.sum*T.points.length ∧
    0 < temporalError D B z α L hL T H ∧
    iterationError D B z α L hL T (picardRule 1) H= -temporalError D B z α L hL T H ∧
    computed D B z α L hL T (picardRule 1) H=spatial D B z α L hL T H.sum ∧
    finalCell a D B z α (picardRule 1) H ≠ exactCell a D B z α H.sum :=
  ⟨spatial_negative D B z α L hL T hs hn hh,temporal_positive D B z α L hL T hs hn hh,
    first_cancel D B z α L hL T hs,first_exact D B z α L hL T hs,distinct_cell D B z α hs hh⟩

end Kasumi.Fan
#print axioms Kasumi.Fan.mean_first
#print axioms Kasumi.Fan.shrink
#print axioms Kasumi.Fan.first_exact
#print axioms Kasumi.Fan.first_cancel
#print axioms Kasumi.Fan.iteration_bound
#print axioms Kasumi.Fan.temporal_bound
#print axioms Kasumi.Fan.total_sign
#print axioms Kasumi.Fan.temporal_positive
#print axioms Kasumi.Fan.spatial_negative
#print axioms Kasumi.Fan.concealed_error
