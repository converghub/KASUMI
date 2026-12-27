import BuriedEffective
import BuriedMinimaxOrder

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
open Extremal
variable {a : Range} {N : ℕ} {S T : Train a}
variable (D : ℝ) (b : ℝ → ℝ) (y α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
  (t : ℝ) (ha : a.lo < a.hi) (hn : 2 ≤ N) (ht : t ∈ Icc 0 (window a))

variable {s ε : ℝ} {v : Range} (h₀ : 0 ≤ s) (hr : Resolution a s N ε v)

theorem gap_scan_abs (hs : 0 ≤ s) (hm : Matches (N-1) S T) (hN : 0 < N) :
    |scan D b y α S s N - scan D b y α T s N| = 2*(lag a s*|lastGap N S T|) := by
  have hp := lag_pos a hs
  rw [observed_gap hN _ _ _ _ _ hm,abs_mul,abs_of_pos (show 0 < 2*lag a s by positivity),mul_assoc]

theorem overlapping {x y z ε : ℝ} (hx : |x-z| ≤ ε) (hy : |y-z| ≤ ε) :
    |x-y| ≤ 2*ε := by
  have h := abs_sub_le x z y
  rw [abs_sub_comm z] at h
  linarith

theorem midpoint_observation {x y ε : ℝ} (h : |x-y| ≤ 2*ε) :
    |x-(x+y)/2| ≤ ε ∧ |y-(x+y)/2| ≤ ε := by
  rw [abs_le] at h
  constructor <;> rw [abs_le] <;> constructor <;> linarith

include hn ht hr h₀
theorem noisy_diameter (hs : S.points.length=N) (hu : T.points.length=N)
    (he : history D b y α L hL S (N-1) = history D b y α L hL T (N-1))
    (z : ℝ) (hx : |scan D b y α S s N-z| ≤ ε) (hy : |scan D b y α T s N-z| ≤ ε) (h : a.lo < a.hi) :
    |readShock D b y α L hL S t-readShock D b y α L hL T t| ≤ 2*worstRadius v N t := by
  have hm := (observation_iff D b y α L hL (by omega)).mp he
  have hg := overlapping hx hy
  rw [gap_scan_abs D b y α h₀ hm (by omega)] at hg
  have hb := inside_resolution h hr h₀ hn hs hu hm (by linarith only [hg])
  have hp : 0 ≤ 64*t := mul_nonneg (by norm_num) ht.1
  rw [gap_formula _ _ _ _ _ _ _ hn ht hm,abs_mul,abs_of_nonneg hp,worstRadius]
  linarith only [mul_le_mul_of_nonneg_left hb hp]

theorem noisy_pair :
    ∃ A B : Train a, ∃ z : ℝ, A.points.length=N ∧ B.points.length=N ∧
      history D b y α L hL A (N-1) = history D b y α L hL B (N-1) ∧
      |scan D b y α A s N-z| ≤ ε ∧ |scan D b y α B s N-z| ≤ ε ∧
      readShock D b y α L hL A t-readShock D b y α L hL B t = 2*worstRadius v N t := by
  let A := rebase (ringTrain v N 0) a hr.low.ge hr.high
  let B := rebase (ringTrain v N π) a hr.low.ge hr.high
  have hN : 0 < N := by omega
  have hm : Matches (N-1) A B := ring_matches (a:=v) (by omega : N-1<N) 0 π
  have hg := gap_scan_abs D b y α h₀ hm hN
  rw [show |lastGap N A B|=amplitude v N from last_ring hN] at hg
  have hv := hg.le.trans (mul_le_mul_of_nonneg_left hr.fits (by norm_num : (0:ℝ) ≤ 2))
  have ⟨hx,hy⟩ := midpoint_observation hv
  refine ⟨A,B,_,ring_count v N 0,ring_count v N π,same_information D b y α L hL hm (by omega),
    hx,hy,?_⟩
  rw [gap_formula _ _ _ _ _ _ _ hn ht hm,worstRadius,
    show inverse A-inverse B=splitRate v N from separated_sums v N hN]
  ring

end Kasumi.Buried
#print axioms Kasumi.Buried.gap_scan_abs
#print axioms Kasumi.Buried.overlapping
#print axioms Kasumi.Buried.midpoint_observation
#print axioms Kasumi.Buried.noisy_diameter
#print axioms Kasumi.Buried.noisy_pair
