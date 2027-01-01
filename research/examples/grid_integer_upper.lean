import grid_integer_chain

namespace Kasumi.Grid.Integer.Sparse

/-! Exact rational squared dual norm followed by one outward rounding.
For every chosen precision the result is the smallest nonnegative
dyadic upper bound at that precision, including the case of zero cost. -/

def ceilRoot (n : ℕ) : ℕ := if n = 0 then 0 else Nat.sqrt (n-1) + 1

theorem ceilRoot_le (n b : ℕ) : ceilRoot n ≤ b ↔ n ≤ b*b := by
  unfold ceilRoot
  split
  · subst n
    simp
  · rw [Nat.succ_le_iff,Nat.sqrt_lt]
    omega

def upper (bits : ℕ) (q : ℚ) : ℚ :=
  (ceilRoot ⌈q * ((2:ℚ)^bits)^2⌉₊:ℚ) / 2^bits

theorem upper_le (bits : ℕ) (q : ℚ) (b : ℕ) :
    upper bits q ≤ (b:ℚ)/2^bits ↔ q ≤ ((b:ℚ)/2^bits)^2 := by
  rw [upper,div_le_div_iff_of_pos_right (by positivity),Nat.cast_le,ceilRoot_le,Nat.ceil_le,
    div_pow,le_div_iff₀ (by positivity),Nat.cast_mul,sq (b:ℚ)]

theorem upper_bound (bits : ℕ) (q : ℚ) : Real.sqrt (q:ℝ) ≤ (upper bits q:ℝ) := by
  have h : q ≤ (upper bits q)^2 :=
    (upper_le bits q (ceilRoot ⌈q * ((2:ℚ)^bits)^2⌉₊)).mp le_rfl
  rw [Real.sqrt_le_iff,← Rat.cast_pow,Rat.cast_nonneg,Rat.cast_le]
  exact ⟨by unfold upper; positivity,h⟩

namespace Model

variable (m : Model) (z : Array ℤ)

def normSquared : ℚ :=
  let p : ℤ := 2*m.T^2*m.C*m.S*m.L
  let sums := Array.ofFn fun i : m.Col => (get z i:ℚ)^2 / (get m.m2 i:ℚ)
  (2*m.L:ℚ) / (p:ℚ)^2 * sums.foldl (·+·) 0

def normUpper (bits : ℕ) := upper bits (m.normSquared z)

theorem normSquared_eq (hc : m.check = true) :
    m.normSquared z = (m.dense hc).cost (vector m.m2.size z) := by
  dsimp only [normSquared]
  rw [← Array.foldl_toList,Array.toList_ofFn,← List.sum_eq_foldl,List.sum_ofFn]
  rfl

theorem normUpper_bound (hc : m.check = true) (bits : ℕ) :
    (m.dense hc).mesh.dual (scaled (m.dense hc).P (vector m.m2.size z)) ≤
    (m.normUpper z bits:ℝ) := by
  rw [Integer.Model.dual_scaled,normUpper,m.normSquared_eq z hc]
  exact upper_bound _ _

theorem radius_upper (hc : m.check = true) (a : ℕ → Input) (n bits : ℕ) :
    m.radius hc a n ≤ ((∑ j ∈ Finset.range n, m.normUpper (m.run (a j)).R0 bits : ℚ):ℝ) := by
  rw [radius,Rat.cast_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [costAt,normUpper,m.normSquared_eq _ hc]
  exact upper_bound _ _

end Model
end Kasumi.Grid.Integer.Sparse

#print axioms Kasumi.Grid.Integer.Sparse.ceilRoot_le
#print axioms Kasumi.Grid.Integer.Sparse.upper_le
#print axioms Kasumi.Grid.Integer.Sparse.upper_bound
#print axioms Kasumi.Grid.Integer.Sparse.Model.normSquared_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.normUpper_bound
#print axioms Kasumi.Grid.Integer.Sparse.Model.radius_upper
