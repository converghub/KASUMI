import ConditionDevices

/-! The Newton table has degree at most floor(k/N). Every shifted reading below order 2N is affine regardless of origin. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open BuriedFV

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {S : List Band} {f : Device}
variable {grid : List ℚ} {η : ℚ}

variable {p q : Pol} {n : ℕ}

theorem gather_size {f : ℕ → Pol} {k n : ℕ} (h : ∀ i<k, (f i).length*N≤n) :
    (gather f k).length*N≤n := by
  induction k with
  | zero => simp [gather]
  | succ k ih =>
    rw [gather,plus_length,max_def]
    split
    · exact h k (by omega)
    exact ih fun i hi => h i (by omega)

theorem attach_size (v : ℕ → ℚ) (i : ℕ) (hp : p.length*N≤m+N) :
    (attach N v i p).length*N≤m+i+N := by
  unfold attach
  split
  · simp only [Fiber.scale,List.length_map]
    omega
  split
  · simp only [Fiber.shift,List.length_append,List.length_replicate,add_mul,one_mul]
    omega
  simp

theorem update_size (v : ℕ → ℚ) (a : Array Pol)
    (h : ∀ i≤n, (pick a i).length*N ≤ i+N) : (update N v n a).length*N≤n+1+N := by
  rw [update,plus_length,max_def]
  split
  · simp only [Fiber.scale,List.length_map]
    refine gather_size fun i hi => ?_
    have h₀ := attach_size v (i+1) (h (n-i) (Nat.sub_le n _))
    omega
  simpa using attach_size (N:=N) (m:=0) (p:=[-((n:ℚ)+1)]) v (n+1) (by simp)

theorem bank_degree (N k : ℕ) (v : ℕ → ℚ) (i : ℕ) (hi : i≤k) :
    (pick (bank N v k) i).length*N ≤ i+N := by
  induction k generalizing i with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hi
    simp [bank,pick]
  | succ k ih =>
    have hs := bank_size N k v
    rw [bank]
    by_cases h : i≤k
    · rw [pick_before _ _ _ (by omega)]
      exact ih _ h
    obtain rfl : i=k+1 := by omega
    rw [←hs,pick_last,hs]
    exact update_size _ _ ih

theorem degree_bound (o : Data) (hf : f∈P) :
    (encoded o P f).p.length*o.n≤f.degree+o.n := by
  unfold encoded encode poly
  refine gather_size fun i hi => ?_
  simp only [Fiber.scale,List.length_map]
  have hh : i≤f.degree := by omega
  exact (bank_degree _ _ _ i (hh.trans (bounded hf))).trans (by omega)

theorem linear_below_twice (o : Data) (hf : f∈P) (hk : f.degree<2*o.n) :
    (encoded o P f).p.length≤2 := by
  by_contra! hv
  have hh := Nat.mul_le_mul_right o.n (show 3≤(encoded o P f).p.length by omega)
  have h := degree_bound o hf
  omega

end Kasumi.Condition
#print axioms Kasumi.Condition.gather_size
#print axioms Kasumi.Condition.attach_size
#print axioms Kasumi.Condition.update_size
#print axioms Kasumi.Condition.bank_degree
#print axioms Kasumi.Condition.degree_bound
#print axioms Kasumi.Condition.linear_below_twice
