import FanCancellation
import BuriedFVOptimality

/-! A reconstruction uses the first rescaled pressure moment and an estimate of shock heat. Exact equality of the six-component max error with the shock error is retained for any step schedule and iteration policy. -/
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

def actual (σ : Policy) (H : List ℝ) : Components where
  compression := readWork D B z α L hL T H.sum
  shock := readShock D B z α L hL T H.sum
  friction := readDrag D B z α T H.sum
  space := spatialError D B z α L hL T H.sum
  time := temporalError D B z α L hL T H
  iterate := iterationError D B z α L hL T σ H

def coefficient (a : Range) (N : ℕ) (P : ℝ) := 8*(N+(P+3*N)*window a-(P+N)/2)
def predictedDrag (a : Range) (N : ℕ) (P t w : ℝ) := 4*(P+7*N)*t+coefficient a N P*w
def predictedGain (L : I → ℝ) (N : ℕ) (P t : ℝ) := 4*t*(P+3*N)+(4*N*t)*(∑ i,L i)
def assemble (a : Range) (α : ℝ) (L : I → ℝ) (σ : Policy) (H : List ℝ)
    (N : ℕ) (P Q F : ℝ) : Components where
  compression := predictedGain L N P H.sum-Q-F
  shock := Q
  friction := F
  space := N*multiplier a α*(thin H.sum-1)-4*H.sum*(P+3*N)
  time := N*multiplier a α*(product implicitRule meanScale 0 H-thin H.sum)
  iterate := N*multiplier a α*(product σ meanScale 0 H-product implicitRule meanScale 0 H)
def complete (a : Range) (α : ℝ) (L : I → ℝ) (σ : Policy) (H : List ℝ)
    (N : ℕ) (P Q : ℝ) :=
  assemble a α L σ H N P Q (predictedDrag a N P H.sum (log (span H.sum)))

theorem measured_drag (ht : t ∈ Icc (0:ℝ) (window a)) :
    readDrag D B z α T t=predictedDrag a T.points.length (Buried.powers T.points 1) t
      (log (span t)) := by
  rw [drag_sum _ _ _ _ _ _ ht]
  unfold friction integrated excess predictedDrag coefficient
  ring

theorem measured_gain (ht : 0 ≤ t) :
    boxGain D B z α L hL T t=predictedGain L T.points.length (Buried.powers T.points 1) t := by
  rw [box_gain _ _ _ _ _ _ _ ht,pressure_gain _ _ _ _ _ _ _ _ ht,predictedGain]
  ring

theorem recover_first (hn : 1 ≤ n) (s : Instant a) :
    Buried.decode a s (fun k => if h : k ≤ n then
      (history D B α T n).powers z s 0 ⟨k,Nat.lt_succ_of_le h⟩ else 0) 1 =
      Buried.powers T.points 1 := by
  rw [←Buried.decoded D (fun _ => z) 0 α T _ _ s.property.1]
  apply Buried.decode_depends
  intro k hk
  simp only [history,dif_pos (hk.trans hn)]
  exact scan_same D B z α T k s.property.1

include hs
theorem recover_terms :
    actual D B z α L hL T σ H =
      complete a α L σ H T.points.length (Buried.powers T.points 1)
        (readShock D B z α L hL T H.sum) := by
  have ht := end_time hs
  have hw := box_law D B z α L hL T ht
  rw [measured_gain _ _ _ _ _ _ _ ht.1,measured_drag _ _ _ _ _ ht] at hw
  have hh : readWork D B z α L hL T H.sum =
      predictedGain L T.points.length (Buried.powers T.points 1) H.sum-
      readShock D B z α L hL T H.sum-
      predictedDrag a T.points.length (Buried.powers T.points 1) H.sum (log (span H.sum)) :=
    by linarith only [hw]
  simp only [actual,hh,complete,assemble,measured_drag _ _ _ _ _ ht,
    spatial_error _ _ _ _ _ _ _ ht.1,temporal_error _ _ _ _ _ _ _ hs,
    iteration_error _ _ _ _ _ _ _ _ hs,scaled]

theorem closed (P Q F : ℝ) :
    closeSum (assemble a α L σ H T.points.length P Q F) = computed D B z α L hL T σ H := by
  rw [computed_formula _ _ _ _ _ _ _ _ hs]
  simp only [closeSum,assemble,predictedGain,scaled]
  ring

theorem exact_sum :
    closeSum (actual D B z α L hL T σ H) = computed D B z α L hL T σ H := by
  rw [recover_terms _ _ _ _ _ _ _ _ hs,complete,closed _ _ _ _ _ _ _ _ hs]

theorem transfer (Q : ℝ) :
    Within K (actual D B z α L hL T σ H)
      (complete a α L σ H T.points.length (Buried.powers T.points 1) Q) ↔
    |readShock D B z α L hL T H.sum-Q| ≤ K := by
  refine ⟨fun h => h.shock,fun h => ?_⟩
  have hn := (abs_nonneg _).trans h
  rw [recover_terms _ _ _ _ _ _ _ _ hs]
  refine ⟨?_,h,?_,?_,?_,?_⟩ <;> simp only [complete,assemble,sub_self,abs_zero] <;> try exact hn
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_left,abs_sub_comm]
  exact h

end Kasumi.Fan
#print axioms Kasumi.Fan.measured_drag
#print axioms Kasumi.Fan.measured_gain
#print axioms Kasumi.Fan.recover_first
#print axioms Kasumi.Fan.recover_terms
#print axioms Kasumi.Fan.closed
#print axioms Kasumi.Fan.exact_sum
#print axioms Kasumi.Fan.transfer
