import MomentArea

/-! An elementary primitive for Taylor remainders on an interval. No derivative is required at the two ends. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

def taylor (D : Jet) (p : ℝ) : ℕ → ℝ → ℝ
  | 0, s => D 0 s
  | n+1, s => taylor D p n s + D (n+1) s * (s-p)^(n+1)

theorem self (D : Jet) (p : ℝ) (n : ℕ) : taylor D p n p=D 0 p := by
  induction n <;> simp_all [taylor]

variable {m : ℕ} (h : Smooth a m D) (hk : k+1<m)
include h hk

theorem taylor_cont (p : ℝ) : ContinuousOn (taylor D p k) (Icc a.lo a.hi) := by
  induction k with
  | zero => exact h.cont 0 (by omega)
  | succ k ih =>
    exact (ih (by omega)).add
      ((h.cont (k+1) (by omega)).mul ((continuousOn_id.sub continuousOn_const).pow _))

theorem taylor_der (p : ℝ) (hx : x∈Ioo a.lo a.hi) :
    HasDerivAt (taylor D p k) (-((k:ℝ)+1)*(D (k+1) x*(x-p)^k)) x := by
  induction k with
  | zero => simpa only [pow_zero,mul_one] using h.der 0 hk x hx
  | succ k ih =>
    have he := (ih (by omega)).add
      ((h.der (k+1) hk x hx).mul (((hasDerivAt_id' x).sub_const p).pow (k+1)))
    convert he using 1
    simp only [Nat.cast_succ,Nat.add_sub_cancel]
    ring

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.self
#print axioms Kasumi.Buried.Moment.taylor_cont
#print axioms Kasumi.Buried.Moment.taylor_der
