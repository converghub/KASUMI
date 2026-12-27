import BuriedTruncate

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

open Extremal
variable {v : Range} {ε s : ℝ}

structure Resolution (a : Range) (s : ℝ) (N : ℕ) (ε : ℝ) (v : Range) : Prop where
  low : v.lo = a.lo
  high : v.hi ≤ a.hi
  fits : saturation a s v N ≤ ε
  full : ε ≤ saturation a s v N ∨ v.hi = a.hi

theorem lag_pos (a : Range) (hs : 0 ≤ s) : 0 < lag a s := by
  have hw := window_pos a
  unfold lag
  positivity

theorem amp_pos (v : Range) (N : ℕ) : 0 ≤ amplitude v N := by
  have hv := sub_nonneg.mpr v.valid
  unfold amplitude span
  positivity

theorem rate_nonneg (v : Range) (hN : 0 < N) : 0 ≤ splitRate v N := by
  have hv := scale_pos v
  have hr := root_bound v N hN
  have h1 := sub_pos.mpr (pow_lt_one₀ hr.1 hr.2 (by decide : 2 ≠ 0))
  exact div_nonneg (mul_nonneg (by positivity) hr.1) (mul_pos hv h1).le

theorem bounded_width (hv : v.lo = a.lo)
    (hn : 2 ≤ N) (hs : S.points.length=N) (ht : T.points.length=N)
    (hm : Matches (N-1) S T) (h : |lastGap N S T| ≤ amplitude v N) :
    |inverse S-inverse T| ≤ splitRate v N := by
  have hN : 0 < N := by omega
  rcases v.valid.eq_or_lt with h0|h0
  · have he : amplitude v N = 0 := by simp [amplitude,span,h0,zero_pow hN.ne']
    have hz := (reciprocal_bound hN hs ht hm).trans (h.trans_eq he)
    exact (nonpos_of_mul_nonpos_left hz (product_pos S)).trans (rate_nonneg v hN)
  have hk : |lastGap N T S| ≤ amplitude v N := by rwa [lastGap,abs_sub_comm]
  exact abs_sub_le_iff.mpr ⟨noisy_reciprocal hv h0 hn hs ht hm h,
    noisy_reciprocal hv h0 hn ht hs (fun i hi => (hm i hi).symm) hk⟩

theorem inside_resolution (ha : a.lo < a.hi) (hr : Resolution a s N ε v)
    (h₀ : 0 ≤ s) (hn : 2 ≤ N) (hs : S.points.length=N) (ht : T.points.length=N)
    (hm : Matches (N-1) S T) (h : lag a s*|lastGap N S T| ≤ ε) :
    |inverse S-inverse T| ≤ splitRate v N := by
  rcases hr.full with he|he
  · exact bounded_width hr.low hn hs ht hm
      (le_of_mul_le_mul_left (h.trans he) (lag_pos a h₀))
  have hv : v=a := by
    have hl := hr.low
    cases a
    cases v
    simp_all only [Range.mk.injEq]
  rw [hv]
  exact largest_abs ha hn hs ht hm

end Kasumi.Buried
#print axioms Kasumi.Buried.lag_pos
#print axioms Kasumi.Buried.amp_pos
#print axioms Kasumi.Buried.rate_nonneg
#print axioms Kasumi.Buried.bounded_width
#print axioms Kasumi.Buried.inside_resolution
