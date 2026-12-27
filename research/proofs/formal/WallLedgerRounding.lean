import WallLedgerDyadic

/-! Exact signed nearest-even rounding on one uniform integer binade.
This proves the rounding primitive, not parsing, exponent selection or
compilation of floating-point instructions. -/

namespace Kasumi.WallLedger
open Kasumi.PressureWork

def GoodRound (x d k : ℤ) :=
  2*|x-d*k| ≤ d ∧ (2*|x-d*k| = d → k % 2 = 0)

def roundParts (q r d : ℤ) :=
  if d < 2*r ∨ (d = 2*r ∧ q % 2 = 1) then q+1 else q

def roundEven (x d : ℤ) := roundParts (x/d) (x%d) d

theorem round_parts (q r d : ℤ) (hlo : 0 ≤ r) (hhi : r < d) :
    GoodRound (d*q+r) d (roundParts q r d) := by
  unfold GoodRound roundParts
  split
  · rw [show d*q+r-d*(q+1) = r-d by ring,abs_of_neg (by omega : r-d < 0)]
    omega
  rw [show d*q+r-d*q=r by ring,abs_of_nonneg hlo]
  omega

theorem rounded (x : ℤ) {d : ℤ} (hd : 0 < d) : GoodRound x d (roundEven x d) := by
  have h := round_parts (x/d) (x%d) d (Int.emod_nonneg x hd.ne') (Int.emod_lt_of_pos x hd)
  rw [Int.ediv_add_emod] at h
  exact h

theorem no_greater_round {x d m n : ℤ} (hd : 0 < d)
    (hm : GoodRound x d m) (hn : GoodRound x d n) : ¬m < n := by
  intro h
  have hu : d*(m+1) ≤ d*n := mul_le_mul_of_nonneg_left (by omega) hd.le
  rw [mul_add,mul_one] at hu
  have hl := le_abs_self (x-d*m)
  have hr := neg_le_abs (x-d*n)
  obtain ⟨am,bm⟩ := hm
  obtain ⟨an,bn⟩ := hn
  have he : n = m+1 := by
    apply mul_left_cancel₀ hd.ne'
    rw [mul_add,mul_one]
    omega
  have hm' := bm (by omega)
  have hn' := bn (by omega)
  omega

theorem unique_round {x d k : ℤ} (hd : 0 < d) :
    GoodRound x d k ↔ k = roundEven x d := by
  constructor
  · intro h
    exact le_antisymm (le_of_not_gt (no_greater_round hd (rounded x hd) h))
      (le_of_not_gt (no_greater_round hd h (rounded x hd)))
  rintro rfl
  exact rounded x hd

theorem true_nearest {x d k : ℤ} (hd : 0 < d) (h : GoodRound x d k) (j : ℤ) :
    |x-d*k| ≤ |x-d*j| := by
  by_cases he : k=j
  · rw [he]
  have hs : 1 ≤ |k-j| := by
    have ht := abs_pos.mpr (sub_ne_zero.mpr he)
    omega
  have ht := mul_le_mul_of_nonneg_left hs hd.le
  rw [mul_one,←abs_of_pos hd,←abs_mul,mul_sub,abs_of_pos hd] at ht
  have hp := abs_sub_le (d*k) x (d*j)
  rw [abs_sub_comm (d*k) x] at hp
  linarith only [ht,hp,h.1]

theorem signed_round (x : ℤ) {d : ℤ} (hd : 0 < d) :
    roundEven (-x) d = -roundEven x d := by
  apply Eq.symm
  apply (unique_round hd).mp
  obtain ⟨h,e⟩ := rounded x hd
  unfold GoodRound
  rw [show -x-d*(-roundEven x d) = -(x-d*roundEven x d) by ring,abs_neg]
  exact ⟨h,fun ht => by have := e ht;omega⟩

theorem large_shift {x d : ℤ} (hd : 0 < d) (h : 2*|x| ≤ d) :
    roundEven x d = 0 := by
  apply Eq.symm
  apply (unique_round hd).mp
  simp [GoodRound,h]

theorem exact_or_tied (x : ℤ) (j : ℕ) :
    GoodRound x (2^j) (roundEven x (2^j)) := rounded x (by positivity)

variable {V E : Type*} [Fintype V] [Fintype E] (g : Mesh V E)

theorem inconsistent_rhs (a b : Vec V) (h : G g a = 0) (hb : dot V a b ≠ 0) :
    ¬ ∃ p : Vec V, B g (J g p) = b := by
  rintro ⟨p,rfl⟩
  apply hb
  rw [green,h,map_zero]
  rfl

end Kasumi.WallLedger

#print axioms Kasumi.WallLedger.round_parts
#print axioms Kasumi.WallLedger.rounded
#print axioms Kasumi.WallLedger.no_greater_round
#print axioms Kasumi.WallLedger.unique_round
#print axioms Kasumi.WallLedger.true_nearest
#print axioms Kasumi.WallLedger.signed_round
#print axioms Kasumi.WallLedger.large_shift
#print axioms Kasumi.WallLedger.exact_or_tied
#print axioms Kasumi.WallLedger.inconsistent_rhs
