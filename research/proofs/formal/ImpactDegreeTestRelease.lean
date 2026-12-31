import ImpactDegreeRelease

/-! An exact root test with no cutoff on rational exponents. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Degree
open IntermediateField Module

variable {K L : FieldQ} {a b c u v x y z : ℝ}

theorem power_mem (ha : a ∈ K) (n : ℤ) : a^n ∈ K := by
  cases n with
  | ofNat n => simpa using K.pow_mem ha n
  | negSucc n => simpa [zpow_negSucc] using K.inv_mem (K.pow_mem ha (n+1))

theorem coprime_powers {p q : ℕ} (h : p.Coprime q) (hx : x ≠ 0)
    (hp : x^p ∈ K) (hq : x^q ∈ K) : x ∈ K := by
  have d := Nat.gcd_eq_gcd_ab p q
  rw [h.gcd_eq_one, Nat.cast_one] at d
  have r : x^(1:ℤ) ∈ K := by
    rw [d,zpow_add₀ hx,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast]
    exact K.mul_mem (power_mem hp _) (power_mem hq _)
  simpa using r

theorem release_test {R : ℝ} {p q : ℕ} (h : p.Coprime q) (hp : 0 < p)
    (hq : 0 < q) (hr : R ∈ K) (hr0 : 0 < R) (hr1 : R < 1)
    (hx : x^2 ∈ K) (hy : y^2 ∈ K) (hx0 : 0 ≤ x) :
    1+x-y = R^((p:ℝ)/(2*q)) ↔
      0 < 1+x-y ∧ (y = 1 ∨ x ∈ K ∧ y ∈ K) ∧
        ∃ u ∈ K, 0 < u ∧ u^q = R ∧ u^p = (1+x-y)^2 := by
  let z := R^((p:ℝ)/(2*q))
  have hz0 : 0 < z := Real.rpow_pos_of_pos hr0 _
  have hz1 : z < 1 := Real.rpow_lt_one hr0.le hr1 (by positivity)
  let r := R^((1:ℝ)/q)
  have r0 : 0 < r := Real.rpow_pos_of_pos hr0 _
  have eq : r^q = R := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast hr0.le, one_div, inv_mul_cancel₀
      (by positivity : (q:ℝ) ≠ 0), Real.rpow_one]
  have ep : r^p = z^2 := by
    dsimp [r,z]
    rw [← Real.rpow_mul_natCast hr0.le, ← Real.rpow_mul_natCast hr0.le]
    congr 1
    push_cast
    field_simp
    ring
  constructor
  · intro he
    change 1+x-y = z at he
    have H : (1+x-y)^(2*q) ∈ K := by
      rw [he,pow_mul,← ep,← pow_mul,Nat.mul_comm,pow_mul,eq]
      exact K.pow_mem hr p
    have h2 := release_square hx hy hx0 (by positivity) H
    refine ⟨he.symm ▸ hz0, release_cancel hx hy hx0 (he.symm ▸ hz1) h2, r, ?_, r0,eq,?_⟩
    · apply coprime_powers h r0.ne'
      · rwa [ep,← he]
      · rwa [eq]
    · rwa [he]
  · rintro ⟨hz,_,u,_,hu,huq,hup⟩
    have hu' : r = u := (pow_left_inj₀ r0.le hu.le hq.ne').mp (eq.trans huq.symm)
    exact (pow_left_inj₀ hz.le hz0.le (by decide : (2:ℕ) ≠ 0)).mp
      (hup.symm.trans (hu' ▸ ep))

end Kasumi.Impact.Envelope.Degree
#print axioms Kasumi.Impact.Envelope.Degree.power_mem
#print axioms Kasumi.Impact.Envelope.Degree.coprime_powers
#print axioms Kasumi.Impact.Envelope.Degree.release_test
