import ImpactGridBoxOutputBound

/-!
An extra sixteen working bits reduce each contribution to the exponential error
budget by a factor of 2^14. Dyadic rounding contracts at least as fast.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

def roundoff (p : ℕ) : ℚ := expBudget p + 4/scale p

/-- Structural recursion exposes the integer base-16384 ceiling logarithm
to kernel reduction. The first argument is a strictly decreasing bound. -/
def blocks : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, n => if n ≤ 1 then 0 else blocks fuel ((n+16384-1)/16384) + 1

def blockCount (n : ℕ) := blocks n n

theorem blocks_eq (fuel n : ℕ) (h : n ≤ fuel) : blocks fuel n = Nat.clog 16384 n := by
  induction fuel generalizing n with
  | zero =>
    have : n = 0 := by omega
    simp [this,blocks]
  | succ fuel ih =>
    rw [blocks,Nat.clog]
    split
    · rename_i hs
      rw [dif_neg (by omega)]
    · rename_i hs
      rw [dif_pos (by omega),ih _ (by omega)]

theorem blockCount_eq (n : ℕ) : blockCount n = Nat.clog 16384 n := blocks_eq n n le_rfl

def bitsFor (ε A : ℚ) : ℕ :=
  16 * max 2 (blockCount ⌈A*roundoff 0/ε⌉₊)

theorem exp_le_roundoff (p : ℕ) : expBudget p ≤ roundoff p :=
  le_add_of_nonneg_right (by positivity)

theorem unit_le_roundoff (p : ℕ) : 4/(scale p:ℚ) ≤ roundoff p :=
  le_add_of_nonneg_left (expBudget_nonneg p)

theorem roundoff_pos (p : ℕ) : 0 < roundoff p :=
  lt_of_lt_of_le (div_pos (by norm_num) (Nat.cast_pos.mpr (scale_pos p))) (unit_le_roundoff p)

theorem exp_block (p : ℕ) : expBudget (p+16) = expBudget p / 16384 := by
  have hl : levels (p+16) = levels p + 1 := by unfold levels; omega
  have hs : scale (p+16) = scale p * 2^16 := pow_add _ _ _
  have ht : scale (levels p + 1) = scale (levels p) * 2 := pow_succ _ _
  simp only [expBudget,initialError,hl,hs,ht,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    pow_succ ((4:ℚ)) (levels p),←div_div,div_pow]
  ring

theorem roundoff_block (p : ℕ) : roundoff (p+16) ≤ roundoff p / 16384 := by
  have hs : scale (p+16) = scale p * 2^16 := pow_add _ _ _
  rw [roundoff,roundoff,exp_block,add_div,hs,Nat.cast_mul,←div_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by norm_num)
    (by decide +kernel))

theorem roundoff_blocks (k : ℕ) : roundoff (16*k) ≤ roundoff 0 / 16384^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,pow_succ,←div_div]
    exact (roundoff_block _).trans (div_le_div_of_nonneg_right ih (by norm_num))

theorem roundoff_at {k : ℕ} (hp : 16*k ≤ p) : roundoff p ≤ roundoff 0 / 16384^k :=
  (add_le_add (expBudget_compare hp (by omega))
    (div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr (scale_pos _))
      (Nat.cast_le.mpr (scale_mono hp)))).trans (roundoff_blocks k)

theorem warmed (hp : 32 ≤ p) : expBudget p ≤ 1 :=
  (expBudget_compare hp (by decide)).trans (by decide +kernel)

theorem bitsFor_min (ε A : ℚ) : 32 ≤ bitsFor ε A :=
  Nat.mul_le_mul_left 16 (le_max_left 2 (blockCount ⌈A*roundoff 0/ε⌉₊))

theorem bitsFor_spec {ε A : ℚ} (hε : 0 < ε) (ha : 0 ≤ A) (hp : bitsFor ε A ≤ p) :
    A * roundoff p ≤ ε := by
  let q := A*roundoff 0/ε
  let k := max 2 (blockCount ⌈q⌉₊)
  have he : ⌈q⌉₊ ≤ 16384^k := (Nat.le_pow_clog (by decide : 1 < 16384) _).trans
    (Nat.pow_le_pow_right (by decide) ((blockCount_eq _).ge.trans (le_max_right _ _)))
  have hq : q ≤ 16384^k := (Nat.le_ceil q).trans (by exact_mod_cast he)
  refine (mul_le_mul_of_nonneg_left (roundoff_at (k:=k) hp) ha).trans ?_
  rw [←mul_div_assoc,div_le_iff₀ (by positivity),mul_comm ε]
  exact (div_le_iff₀ hε).mp hq

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.blocks_eq
#print axioms Kasumi.Impact.Port.GridBox.blockCount_eq
#print axioms Kasumi.Impact.Port.GridBox.exp_le_roundoff
#print axioms Kasumi.Impact.Port.GridBox.unit_le_roundoff
#print axioms Kasumi.Impact.Port.GridBox.roundoff_pos
#print axioms Kasumi.Impact.Port.GridBox.exp_block
#print axioms Kasumi.Impact.Port.GridBox.roundoff_block
#print axioms Kasumi.Impact.Port.GridBox.roundoff_blocks
#print axioms Kasumi.Impact.Port.GridBox.roundoff_at
#print axioms Kasumi.Impact.Port.GridBox.warmed
#print axioms Kasumi.Impact.Port.GridBox.bitsFor_min
#print axioms Kasumi.Impact.Port.GridBox.bitsFor_spec
