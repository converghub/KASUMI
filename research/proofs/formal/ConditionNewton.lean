import ConditionBands

/-! Newton traces are rational polynomials in the one unknown constant. Terms beyond N vanish exactly and do not enter the convolution. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}

def attach (N : ℕ) (v : ℕ → ℚ) (i : ℕ) (p : Pol) :=
  if i<N then scale (v i) p else if i=N then shift p 1 else []

def gather (f : ℕ → Pol) : ℕ → Pol
  | 0 => []
  | n+1 => plus (gather f n) (f n)

def pick (a : Array Pol) (i : ℕ) := a[i]?.getD []

def update (N : ℕ) (v : ℕ → ℚ) (n : ℕ) (a : Array Pol) :=
  let init := attach N v (n+1) [-((n:ℚ)+1)]
  let rest := gather (fun i => attach N v (i+1) (pick a (n-i))) (min n N)
  plus init (scale (-1) rest)

def bank (N : ℕ) (v : ℕ → ℚ) : ℕ → Array Pol
  | 0 => #[[N]]
  | n+1 =>
    let a := bank N v n
    a.push (update N v n a)

theorem attach_at (N : ℕ) (v : ℕ → ℚ) (i : ℕ) (p : Pol) (x : ℝ) :
    E (attach N v i p) x = E p x * put N (realRow v) x i := by
  unfold attach put realRow
  split_ifs <;> simp [scaled,Fiber.shifted,E,mul_comm]

theorem gather_at (f : ℕ → Pol) (n : ℕ) (x : ℝ) :
    E (gather f n) x=∑ i ∈ Finset.range n, E (f i) x := by
  induction n with
  | zero => simp [gather,E]
  | succ n ih => rw [gather,added,ih,Finset.sum_range_succ]

theorem short_sum (N k : ℕ) (v : ℕ → ℚ) (f : ℕ → ℝ) (x : ℝ) :
    ∑ i ∈ Finset.range (min k N), f i*put N (realRow v) x (i+1)=
    ∑ i ∈ Finset.range k, f i*put N (realRow v) x (i+1) := by
  refine Finset.sum_subset (Finset.range_mono (min_le_left ..)) (fun i hi hn => ?_)
  have := Finset.mem_range.mp hi
  have := (not_iff_not.mpr Finset.mem_range).mp hn
  simp [put,show ¬i+1<N by omega,show i+1≠N by omega]

theorem bank_size (N k : ℕ) (v : ℕ → ℚ) : (bank N v k).size=k+1 := by
  induction k <;> simp_all [bank]

theorem pick_before (A : Array Pol) (p : Pol) (i : ℕ) (hi : i<A.size) :
    pick (A.push p) i=pick A i := by
  simp [pick,Array.getElem?_push,hi,hi.ne]

theorem pick_last (A : Array Pol) (p : Pol) : pick (A.push p) A.size=p := by
  simp [pick,Array.getElem?_push]

theorem update_at (N n : ℕ) (v : ℕ → ℚ) (a : Array Pol) (x : ℝ)
    (h : ∀ i ≤ n, E (pick a i) x=moments N (put N (realRow v) x) i) :
    E (update N v n a) x=moments N (put N (realRow v) x) (n+1) := by
  rw [update,added,attach_at,scaled,gather_at,moments]
  simp only [attach_at,h _ (Nat.sub_le n _),Rat.cast_neg,Rat.cast_one,E,List.length_nil,
    pow_zero,mul_one,add_zero,Rat.cast_add,Rat.cast_natCast,neg_one_mul]
  rw [short_sum (f:=fun i => moments N (put N (realRow v) x) (n-i))]
  ring

theorem bank_at (N k : ℕ) (v : ℕ → ℚ) (x : ℝ) (i : ℕ) (hi : i≤k) :
    E (pick (bank N v k) i) x=moments N (put N (realRow v) x) i := by
  induction k generalizing i with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hi
    simp [bank,pick,E,moments]
  | succ k ih =>
    have hs := bank_size N k v
    rw [bank]
    by_cases h : i≤k
    · rw [pick_before _ _ _ (by omega),ih _ h]
    obtain rfl : i=k+1 := by omega
    rw [←hs,pick_last,hs]
    exact update_at _ _ _ _ _ ih

end Kasumi.Condition
#print axioms Kasumi.Condition.attach_at
#print axioms Kasumi.Condition.gather_at
#print axioms Kasumi.Condition.short_sum
#print axioms Kasumi.Condition.bank_size
#print axioms Kasumi.Condition.pick_before
#print axioms Kasumi.Condition.pick_last
#print axioms Kasumi.Condition.update_at
#print axioms Kasumi.Condition.bank_at
