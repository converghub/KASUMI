import ImpactGridBoxPreparedSpec

/-!
Count the rounded scalar products in the two binary kernels of a shared
evaluation. A pair uses four such products per endpoint. Above 32 sweeps
a separate correction power uses one per endpoint. These counts exclude
the exponential routines, exact scalar arithmetic and operand bit sizes.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

inductive Chain where
  | zero
  | one
  | even (c : Chain)
  | odd (c : Chain)

def chain : ℕ → ℕ → Chain
  | 0, _ => .zero
  | k+1, n =>
    if n = 0 then .zero else if n = 1 then .one else
      let c := chain k (n/2)
      if n % 2 = 0 then .even c else .odd c

def evaluateChain {α : Type} (e a : α) (op : α → α → α) : Chain → α
  | .zero => e
  | .one => a
  | .even c =>
    let v := evaluateChain e a op c
    op v v
  | .odd c =>
    let v := evaluateChain e a op c
    op (op v v) a

def products : Chain → ℕ
  | .zero => 0
  | .one => 0
  | .even c => products c + 1
  | .odd c => products c + 2

theorem chain_jet (b : Bool) (p : ℕ) (a : Jet) (k n : ℕ) :
    evaluateChain ⟨scale p,scale p,0⟩ a (pair b p) (chain k n) = jet b p a k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [chain,jet]
    split_ifs <;> simp only [evaluateChain,ih]

theorem chain_power (b : Bool) (p a k n : ℕ) :
    evaluateChain (scale p) a (times b p) (chain k n) = powBits b p a k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [chain,powBits]
    split_ifs <;> simp only [evaluateChain,ih]

theorem chain_count (k n : ℕ) : products (chain k n) ≤ 2*n.log2 := by
  induction k generalizing n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    by_cases h : n ≤ 1
    · rw [chain]
      split
      · exact Nat.zero_le _
      rw [if_pos (by omega)]
      exact Nat.zero_le _
    have h₁ : 2^((n/2).log2) ≤ n/2 := (Nat.le_log2 (by omega)).mp le_rfl
    have h₂ : (n/2).log2+1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by rw [pow_succ]; omega)
    specialize ih (n/2)
    rw [chain,if_neg (by omega),if_neg (by omega)]
    split <;> simp only [products] <;> omega

def binaryProducts (d : Grid) :=
  8*products (chain (2*d.n) (2*d.n)) + if d.j ≤ 32 then 0 else 2*products (chain d.j d.j)

theorem binaryProducts_bound (d : Grid) :
    binaryProducts d ≤ 16*(2*d.n).log2 + if d.j ≤ 32 then 0 else 4*d.j.log2 := by
  have hn := chain_count (2*d.n) (2*d.n)
  have hj := chain_count d.j d.j
  unfold binaryProducts
  split <;> omega

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.chain_jet
#print axioms Kasumi.Impact.Port.GridBox.chain_power
#print axioms Kasumi.Impact.Port.GridBox.chain_count
#print axioms Kasumi.Impact.Port.GridBox.binaryProducts_bound
