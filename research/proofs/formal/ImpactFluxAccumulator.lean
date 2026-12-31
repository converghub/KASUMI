import ImpactFluxDetermination

/-! Division-free replay for the polynomial and next coefficient. All three integers share a denominator. The recurrence never forms a large reduced rational. -/
namespace Kasumi.Impact.CubicFlux.Certificate
open Set

variable {α w t q : ℚ} {n : ℕ}


structure Acc where
  den : ℕ
  total : ℕ
  next : ℕ

def accum (α w : ℚ) : ℕ → Acc
  | 0 => ⟨1,0,2⟩
  | n+1 =>
    let z := accum α w n
    let m := α.den * w.den * (n+4)
    let k := (2*α.den+(n+1)*α.num.natAbs)*w.num.natAbs
    ⟨z.den*m,(z.total+z.next)*m,z.next*k⟩

theorem abs_num (hq : 0 ≤ q) : (q.num.natAbs:ℝ) = (q:ℝ)*q.den := by
  have h₁ : (q.num:ℚ) = q.num.natAbs := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)]
  have h₂ : (q.num.natAbs:ℚ) = q*q.den :=
    h₁.symm.trans ((div_eq_iff (by exact_mod_cast q.den_pos.ne')).mp q.num_div_den)
  exact_mod_cast h₂

theorem denominator (α w : ℚ) (n : ℕ) : 0 < (accum α w n).den := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    have ha := α.den_pos
    have hw := w.den_pos
    simp only [accum]
    positivity

theorem accumulator (ha : 0 ≤ α) (hw : 0 ≤ w) (n : ℕ) :
    let z := accum α w n
    (z.total:ℝ) = z.den * series α n w ∧ (z.next:ℝ) = z.den * coeff α n * (w:ℝ)^n := by
  induction n with
  | zero => simp [accum,series,coeff]
  | succ n ih =>
    dsimp only [accum]
    rw [series,coeff,rate,pow_succ]
    push_cast
    rw [ih.1,ih.2,abs_num ha,abs_num hw]
    constructor
    · ring
    field_simp
    ring

end Kasumi.Impact.CubicFlux.Certificate
#print axioms Kasumi.Impact.CubicFlux.Certificate.abs_num
#print axioms Kasumi.Impact.CubicFlux.Certificate.denominator
#print axioms Kasumi.Impact.CubicFlux.Certificate.accumulator
