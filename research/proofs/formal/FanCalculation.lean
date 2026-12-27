import FanFamily
import FanJoint

/-! End-to-end connection for nonempty trains. All formulas are statements about measured fields, a uniquely projected three-dimensional box, and conservative finite-volume equations with the same constitutive law. -/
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

structure Calculation (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (T : Train a)
    (σ : Policy) (H : List ℝ) : Prop where
  valid : Schedule a 0 H
  physical : α ≠ 0 → ∀ p ∈ T.points, ∀ hp : Admits a p, ∀ t ∈ Icc 0 (window a),
    ∀ r : ℝ, r^2=1 → Sector D B z α r L hL hp t
  projection : ∀ q, ConservesAverage (trainSize T 0) (columnRead D B z α T 0) q L hL ↔
    q=initialRow a D B z α
  consistent : exactCell a D B z α 0=initialRow a D B z α
  spatial : ∀ u ∈ Icc 0 H.sum, ALEAt D B z L hL (exactCell a D B z α) u
  unique : ∀ q, q 0=initialRow a D B z α → (∀ u ∈ Icc 0 H.sum, ALEAt D B z L hL q u) →
    q H.sum=exactCell a D B z α H.sum
  implicit : ∀ q, track D B z L hL implicitRule 0 H (initialRow a D B z α) q ↔
    q=finalCell a D B z α implicitRule H
  iterate : ∀ q, track D B z L hL σ 0 H (initialRow a D B z α) q ↔ q=finalCell a D B z α σ H
  physical_budget : boxGain D B z α L hL T H.sum =
    readWork D B z α L hL T H.sum+readShock D B z α L hL T H.sum+readDrag D B z α T H.sum
  closure : closeSum (actual D B z α L hL T σ H) = computed D B z α L hL T σ H
  time_bound : |temporalError D B z α L hL T H| ≤ scaled α T*tails (picardRule 1) 0 H
  iterate_bound : |iterationError D B z α L hL T σ H| ≤ scaled α T*tails σ 0 H
  erased : 0 < H.sum → (∀ i, heat (vel (column D B z α T H.sum))
      (autonomous (column D B z α T H.sum)) i=0) ∧
    32*T.points.length*H.sum < readDrag D B z α T H.sum
  negative : 0 < H.sum → spatialError D B z α L hL T H.sum < -16*H.sum*T.points.length
  positive : 0 < H.sum → 0 < temporalError D B z α L hL T H

include hs
theorem calculation (hn : 0 < T.points.length) :
    Calculation D B z α L hL T σ H :=
  ⟨hs,fun ha _ _ h _ ht r hr => sector h ht D B z α r hr L hL ha,
    column_start D B z α L hL T hn,initial_match ..,
    fun _ hu => spatial_solves D B z α L hL a hu.1,
    fun _ hq => spatial_unique D B z α L hL hq (end_time hs).1,
    fun _ => final_iff D B z α L hL implicitRule hs,fun _ => final_iff D B z α L hL σ hs,
    box_law D B z α L hL T (end_time hs),exact_sum D B z α L hL T σ hs,
    temporal_bound D B z α L hL T hs,iteration_bound D B z α L hL T σ hs,
    fun hh => column_erasure D B z α L hL T hn (end_time hs) _
      ((column_iff D B z α L hL T hn (end_time hs) _).mpr rfl) hh,
    spatial_negative D B z α L hL T hs hn,temporal_positive D B z α L hL T hs hn⟩

theorem all_mach_joint {M : ℝ} (hm : 0 ≤ M) (ha : a.lo < a.hi) (hN : 2 ≤ N)
    (hu : 0 ≤ u) (he : 0 ≤ ε) :
    speedMach (value (M*√2) 0 0 (outerLayer 1) 0 2 1)=M ∧
    (∀ T : Train a, T.points.length=N → Calculation (M*√2) 0 z α L hL T σ H) ∧
    ((∃ E : History a (N-1) → ℝ → Components, ∀ T : Train a, T.points.length=N →
      ∀ y : ℝ, |scan (M*√2) 0 z α T u N-y| ≤ ε →
        Within K (actual (M*√2) 0 z α L hL T σ H) (E (history (M*√2) 0 α T (N-1)) y)) ↔
      Buried.worstRadius (Buried.effective a u N ε hu he) N H.sum ≤ K) := by
  have hx : speedMach (value (M*√2) 0 0 (outerLayer 1) 0 (1*2) 1)=M := edge_mach 1 M hm
  rw [one_mul] at hx
  exact ⟨hx,fun S hS => calculation (M*√2) 0 z α L hL S σ hs (by omega),
    joint_minimax_noise (M*√2) 0 z α L hL σ hs ha hN hu he K⟩

end Kasumi.Fan
#print axioms Kasumi.Fan.calculation
#print axioms Kasumi.Fan.all_mach_joint
