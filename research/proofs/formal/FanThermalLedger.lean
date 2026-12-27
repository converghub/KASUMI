import FanContrast

/-! True heat and signed errors measured on the expanding volume. Storage, work and the three numerical contributions refer to the same projected initial conservative state. -/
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

def multiplier (a : Range) (α : ℝ) := 16*BuriedFV.density a*initialMean a α
def scaled (α : ℝ) (T : Train a) := T.points.length*multiplier a α
def spatial (t : ℝ) := T.points.length * volumeGain D B z α L hL a t (exactCell a D B z α t)
def computed (σ : Policy) (H : List ℝ) :=
  T.points.length * volumeGain D B z α L hL a H.sum (finalCell a D B z α σ H)
def spatialError (t : ℝ) := spatial D B z α L hL T t-boxGain D B z α L hL T t
def temporalError (H : List ℝ) :=
  computed D B z α L hL T implicitRule H-spatial D B z α L hL T H.sum
def iterationError (σ : Policy) (H : List ℝ) :=
  computed D B z α L hL T σ H-computed D B z α L hL T implicitRule H

theorem multiplier_pos (a : Range) : 0 < multiplier a α :=
  mul_pos (mul_pos (by norm_num) (BuriedFV.density_pos a)) (mean_positive α a)

theorem scaled_pos (hn : 0 < T.points.length) : 0 < scaled α T :=
  mul_pos (by positivity) (multiplier_pos α a)

theorem row_store (ht : 0 ≤ t) (hp : positive (profile c d)) :
    thermalStore L hL t (row a D B z t (profile c d)) =
      16*BuriedFV.density a*c+size t*(∑ i,L i) := by
  simp only [thermalStore,fun i => row_internal D B z L hL i a t _ hp ht]
  norm_num [Fin.sum_univ_three,mass,profile,mode,s,j]
  ring

theorem gain_scaled (ht : 0 ≤ t) (hp : positive (profile (initialMean a α*c) d)) :
    volumeGain D B z α L hL a t (row a D B z t (profile (initialMean a α*c) d)) =
      multiplier a α*(c-1)+4*t*(∑ i,L i) := by
  rw [volumeGain,initialRow,initialT,row_store _ _ _ _ _ ht hp,row_store _ _ _ _ _ le_rfl
    (show positive (profile (initialMean a α) (startGap a)) from initial_positive α a)]
  unfold multiplier size span
  ring

theorem spatial_formula (ht : 0 ≤ t) :
    spatial D B z α L hL T t=scaled α T*(thin t-1)+4*T.points.length*t*(∑ i,L i) := by
  rw [spatial,exactCell,exactT,gain_scaled _ _ _ _ _ _ ht (exact_positive α a ht),scaled]
  ring

theorem computed_formula (hs : Schedule a 0 H) :
    computed D B z α L hL T σ H =
      scaled α T*(product σ meanScale 0 H-1)+4*T.points.length*H.sum*(∑ i,L i) := by
  rw [computed,finalCell,finalT,
    gain_scaled _ _ _ _ _ _ (end_time hs).1 (final_positive α σ hs),scaled]
  ring

theorem spatial_error (ht : 0 ≤ t) :
    spatialError D B z α L hL T t =
      scaled α T*(thin t-1)-4*t*(Buried.powers T.points 1+3*T.points.length) := by
  rw [spatialError,spatial_formula _ _ _ _ _ _ _ ht,
    box_gain _ _ _ _ _ _ _ ht,pressure_gain _ _ _ _ _ _ _ _ ht]
  ring

theorem temporal_error (hs : Schedule a 0 H) :
    temporalError D B z α L hL T H =
      scaled α T*(product implicitRule meanScale 0 H-thin H.sum) := by
  rw [temporalError,computed_formula _ _ _ _ _ _ _ _ hs,
    spatial_formula _ _ _ _ _ _ _ (end_time hs).1]
  ring

theorem iteration_error (hs : Schedule a 0 H) :
    iterationError D B z α L hL T σ H =
      scaled α T*(product σ meanScale 0 H-product implicitRule meanScale 0 H) := by
  rw [iterationError,computed_formula _ _ _ _ _ _ _ _ hs,computed_formula _ _ _ _ _ _ _ _ hs]
  ring

theorem joint_balance (hs : Schedule a 0 H) :
    computed D B z α L hL T σ H-readWork D B z α L hL T H.sum =
      readShock D B z α L hL T H.sum+readDrag D B z α T H.sum+
      spatialError D B z α L hL T H.sum+temporalError D B z α L hL T H+
      iterationError D B z α L hL T σ H := by
  rw [spatialError,temporalError,iterationError,box_law _ _ _ _ _ _ _ (end_time hs)]
  ring

end Kasumi.Fan
#print axioms Kasumi.Fan.multiplier_pos
#print axioms Kasumi.Fan.scaled_pos
#print axioms Kasumi.Fan.row_store
#print axioms Kasumi.Fan.gain_scaled
#print axioms Kasumi.Fan.spatial_formula
#print axioms Kasumi.Fan.computed_formula
#print axioms Kasumi.Fan.spatial_error
#print axioms Kasumi.Fan.temporal_error
#print axioms Kasumi.Fan.iteration_error
#print axioms Kasumi.Fan.joint_balance
