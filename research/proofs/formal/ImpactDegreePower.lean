import ImpactDegreePrimitive

/-! Descent of positive integer powers inside real quadratic extensions. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Degree
open IntermediateField Module

variable {K L : FieldQ} {a b c u v x y z : ℝ}

theorem powers_conjugate (ha : a ∈ K) (hx : x^2 ∈ K) (n : ℕ) :
    (a+x)^n+(a-x)^n ∈ K ∧ ((a+x)^n-(a-x)^n)*x ∈ K := by
  induction n with
  | zero => simp only [pow_zero, sub_self, zero_mul]; exact ⟨K.add_mem K.one_mem K.one_mem,K.zero_mem⟩
  | succ n ih =>
    constructor
    · convert K.add_mem (K.mul_mem ih.1 ha) ih.2 using 1
      ring
    · convert K.add_mem (K.mul_mem ih.2 ha) (K.mul_mem ih.1 hx) using 1
      ring

/-- In a real quadratic extension, an element whose nonzero power is in the
ground field already has its square in that field. -/
theorem power_descent (ha : a ∈ K) (hx : x^2 ∈ K)
    {n : ℕ} (hn : n ≠ 0) (h : (a+x)^n ∈ K) : (a+x)^2 ∈ K := by
  by_cases hk : x ∈ K
  · exact K.pow_mem (K.add_mem ha hk) 2
  have p := powers_conjugate ha hx n
  have d : (a-x)^n ∈ K := by simpa using K.sub_mem p.1 h
  have e : (a+x)^n = (a-x)^n := by
    by_contra he
    exact hk ((scaled_iff (K.sub_mem h d) (sub_ne_zero.mpr he)).mp p.2)
  have e' : (a+x)^2 = (a-x)^2 := by
    apply (pow_left_inj₀ (sq_nonneg (a+x)) (sq_nonneg (a-x)) hn).mp
    rw [← pow_mul, ← pow_mul, Nat.mul_comm, pow_mul, pow_mul, e]
  have h0 : a = 0 := by
    have : a*x = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right (fun he => hk (he.symm ▸ K.zero_mem))
  simpa only [h0,zero_add] using hx

theorem in_step_square (hx : x^2 ∈ K) (hy : y ∈ step K x hx)
    {n : ℕ} (hn : n ≠ 0) (h : y^n ∈ K) : y^2 ∈ K := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hy
  exact power_descent ha (by rw [mul_pow]; exact K.mul_mem (K.pow_mem hb 2) hx) hn h

end Kasumi.Impact.Envelope.Degree
#print axioms Kasumi.Impact.Envelope.Degree.powers_conjugate
#print axioms Kasumi.Impact.Envelope.Degree.power_descent
#print axioms Kasumi.Impact.Envelope.Degree.in_step_square
