import BuriedAlias

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {N : ℕ} {S T : Train a}

def lastGap (N : ℕ) (S T : Train a) := powers S.points N-powers T.points N
def amplitude (a : Range) (N : ℕ) := 4*(N:ℝ)*(span a/2)^N
def saturation (a : Range) (s : ℝ) (b : Range) (N : ℕ) := lag a s*amplitude b N

variable (hN : 0 < N)
include hN

theorem last_ring :
    |lastGap N (ringTrain a N 0) (ringTrain a N π)| = amplitude a N := by
  have hs : 0 ≤ span a := div_nonneg (sub_nonneg.mpr a.valid) (by norm_num)
  unfold lastGap ringTrain
  rw [missing_moment N _ _ hN,abs_mul,abs_of_nonneg (show 0 ≤ 4*(N:ℝ) by positivity),
    abs_pow,abs_div,abs_neg,abs_of_nonneg hs,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
  rfl

theorem observed_gap (D : ℝ) (b : ℝ → ℝ) (y α s : ℝ) (hm : Matches (N-1) S T) :
    scan D b y α S s N - scan D b y α T s N = 2*lag a s*lastGap N S T := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hs := scan_update D b y α S s m
  have ht := scan_update D b y α T s m
  rw [match_scan D b y α s hm m le_rfl,hm m le_rfl] at hs
  unfold lastGap
  linear_combination hs-ht

theorem translated_difference (hm : Matches (N-1) S T) (m k : ℕ) (hk : m+k=N) :
    translate (powers S.points) m k-translate (powers T.points) m k =
      (-1:ℝ)^m*lastGap N S T := by
  induction m generalizing k with
  | zero =>
    rw [←show k=N by omega]
    simp [translate,lastGap]
  | succ m ih =>
    rw [translate,translate,translate_equal (U:=powers T.points) m k
      (fun i hi => hm i (by omega)),pow_succ]
    linear_combination -ih (k+1) (by omega)

theorem negative_difference (hm : Matches (N-1) S T) :
    negatives S.points N-negatives T.points N = (-1:ℝ)^N*lastGap N S T := by
  simpa [translate_powers,negatives] using translated_difference hN hm N 0 (by omega)

end Kasumi.Buried
#print axioms Kasumi.Buried.last_ring
#print axioms Kasumi.Buried.observed_gap
#print axioms Kasumi.Buried.translated_difference
#print axioms Kasumi.Buried.negative_difference
