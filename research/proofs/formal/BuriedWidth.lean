import BuriedWorstCase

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

theorem equal_linear (hm : Matches (N-1) S T) (h : 1 ≤ N-1) :
    testSum S.points (fun z => 1*z+(-5)) = testSum T.points (fun z => 1*z+(-5)) := by
  have he := hm 1 h
  simp only [powers,pow_one] at he
  simp only [one_mul,test_add,test_constant,match_length hm,he]

include hn ht
theorem gap_formula (hm : Matches (N-1) S T) :
    readShock D b y α L hL S t-readShock D b y α L hL T t =
      64*t*(inverse S-inverse T) := by
  rw [shock_sum _ _ _ _ _ _ _ _ ht,shock_sum _ _ _ _ _ _ _ _ ht,rates_rewritten,
    rates_rewritten,equal_linear hm (by omega),inverse,inverse]
  ring

include ha
theorem diameter (hs : S.points.length=N) (hu : T.points.length=N)
    (he : history D b y α L hL S (N-1) = history D b y α L hL T (N-1)) :
    |readShock D b y α L hL S t-readShock D b y α L hL T t| ≤ 64*t*splitRate a N := by
  have hm := (observation_iff D b y α L hL (by omega)).mp he
  have hp : 0 ≤ 64*t := mul_nonneg (by norm_num) ht.1
  rw [gap_formula _ _ _ _ _ _ _ hn ht hm,abs_mul,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (largest_abs ha hn hs hu hm) hp

theorem extremizer (hs : S.points.length=N) (hu : T.points.length=N)
    (he : history D b y α L hL S (N-1) = history D b y α L hL T (N-1))
    (hq : readShock D b y α L hL S t-readShock D b y α L hL T t = 64*t*splitRate a N)
    (ht' : 0 < t) :
    prodP S.points=prodP (ringTrain a N 0).points ∧
    prodP T.points=prodP (ringTrain a N π).points := by
  have hm := (observation_iff D b y α L hL (by omega)).mp he
  rw [gap_formula _ _ _ _ _ _ _ hn ht hm] at hq
  exact equality ha hn hs hu hm (mul_left_cancel₀ (by positivity) hq)

end Kasumi.Buried
#print axioms Kasumi.Buried.equal_linear
#print axioms Kasumi.Buried.gap_formula
#print axioms Kasumi.Buried.diameter
#print axioms Kasumi.Buried.extremizer
