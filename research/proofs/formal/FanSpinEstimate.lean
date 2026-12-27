import FanChannels
import FanAssembly

/-! A pressure-free estimate of all six components from two integrated vorticity-and-slip channels. The reconstruction works at any sampling time in the window and closes the budget even on perturbed readings. -/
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

variable (hu : u ∈ Icc (0:ℝ) (window a)) (ha : α ≠ 0)

def fromPair (a : Range) (N : ℕ) (u : ℝ) (v : Channels) :=
  N+(v.1+v.2)/(4*lag a u)
def shockSlope (a : Range) (u t : ℝ) := t/lag a u
def dragSlope (a : Range) (u t : ℝ) :=
  (t+(2*window a-1)*log (span t))/lag a u
def estimate (a : Range) (α : ℝ) (L : I → ℝ) (σ : Policy) (H : List ℝ)
    (N : ℕ) (u : ℝ) (v : Channels) :=
  complete a α L σ H N (fromPair a N u v) (shockSlope a u H.sum*v.1)

theorem pressure_pair (hu : 0 ≤ u) :
    fromPair a T.points.length u (expected T u)=Buried.powers T.points 1 := by
  rw [fromPair,split_moment,mul_div_cancel_left₀ _ (by have := Buried.lag_pos a hu;positivity)]
  ring

theorem shock_pair (hu : 0 ≤ u) (ht : t ∈ Icc (0:ℝ) (window a)) :
    shockSlope a u t*(expected T u).1=readShock D B z α L hL T t := by
  rw [shock_link _ _ _ _ _ _ _ _ ht,Buried.shock_sum _ _ _ _ _ _ _ _ ht]
  have hv := Buried.lag_pos a hu
  simp only [expected,shockSlope]
  field_simp
  ring

theorem slope_bounds (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ dragSlope a u t ∧ dragSlope a u t ≤ shockSlope a u t := by
  have hl := Buried.lag_pos a hu
  have hp := log_nonneg (show 1 ≤ span t by unfold span;linarith only [ht])
  have he : log (span t) ≤ t := by simpa [span] using log_le_sub_one_of_pos (span_pos ht)
  refine ⟨div_nonneg ?_ hl.le,div_le_div_of_nonneg_right ?_ hl.le⟩
  · linarith only [he,mul_nonneg (window_pos a).le hp]
  linarith only [mul_le_mul_of_nonneg_right (window_lt a).le hp,hp]

include hs
theorem estimate_expected (hu : 0 ≤ u) :
    estimate a α L σ H T.points.length u (expected T u)=actual D B z α L hL T σ H := by
  rw [estimate,pressure_pair T hu,shock_pair D B z α L hL T hu (end_time hs),
    recover_terms _ _ _ _ _ _ _ _ hs]

include ha hu
theorem sensor_recovers :
    estimate a α L σ H T.points.length u (signals D B z α T u)=actual D B z α L hL T σ H := by
  rw [signals_exact hu D B z α ha T,estimate_expected D B z α L hL T σ hs hu.1]

omit ha hu in
theorem sensor_closure (v : Channels) :
    closeSum (estimate a α L σ H T.points.length u v)=computed D B z α L hL T σ H :=
  closed D B z α L hL T σ hs _ _ _

end Kasumi.Fan
#print axioms Kasumi.Fan.pressure_pair
#print axioms Kasumi.Fan.shock_pair
#print axioms Kasumi.Fan.slope_bounds
#print axioms Kasumi.Fan.estimate_expected
#print axioms Kasumi.Fan.sensor_recovers
#print axioms Kasumi.Fan.sensor_closure
