import SparseSign

/-! Peel off an arbitrary missing block of powers by dividing by a monomial. -/
noncomputable section
namespace Kasumi.Buried.Moment.Sparse
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {R W : Train a} {d e : ℝ} {P Q : ℝ[X]}

variable {F G H J : ℝ → ℝ} {U : Finset ℝ} {R₀ R₁ : Finset ℕ} {c b₀ : ℕ → ℝ}

variable {o : ℝ}
theorem pos (ho : o≤a.lo) (hx : x∈Ioo a.lo a.hi) : 0<x-o := sub_pos.mpr (ho.trans_lt hx.1)

theorem reciprocal (ho : o≤a.lo) (n k : ℕ) :
    alternating a n (fun x => (x-o)⁻¹^(k+1)) := by
  induction n generalizing k with
  | zero => exact fun x hx => pow_pos (_root_.inv_pos.mpr (pos ho hx)) _
  | succ n ih =>
    refine ⟨fun x hx => pow_pos (_root_.inv_pos.mpr (pos ho hx)) _,_,
      scale (ih (k+1)) (show 0<(k:ℝ)+1 by positivity),?_⟩
    intro x hx
    have ht := (hasDerivAt_pow (k+1) (x-o)⁻¹).comp x ((hasDerivAt_inv (pos ho hx).ne').comp x ((hasDerivAt_id' x).sub_const o))
    simp only [Nat.cast_succ,Nat.add_sub_cancel,Function.comp_def,mul_one] at ht
    convert ht using 1
    rw [pow_succ,pow_succ,←inv_pow]
    ring

theorem divide (ho : o≤a.lo) (hf : alternating a n F) (k : ℕ) :
    alternating a n (fun p => F p/(p-o)^k) := by
  cases k with
  | zero => simpa only [pow_zero,div_one] using hf
  | succ k => simpa only [div_eq_mul_inv,inv_pow] using times hf (reciprocal ho n k)

theorem pole_sign (a : Range) (n k : ℕ) :
    alternating a n (pole k) := by
  induction n generalizing k with
  | zero =>
    exact fun x hx => Balanced.pole_pos k (a.strong.trans hx.1)
  | succ n ih =>
    refine ⟨fun x hx => Balanced.pole_pos k (a.strong.trans hx.1),_,
      scale (ih (k+1)) (show 0<(k:ℝ)+1 by positivity),?_⟩
    intro x hx
    simpa only [neg_mul] using (pole_regular k (a.strong.trans hx.1)).hasDerivAt

end Kasumi.Buried.Moment.Sparse
#print axioms Kasumi.Buried.Moment.Sparse.pos
#print axioms Kasumi.Buried.Moment.Sparse.reciprocal
#print axioms Kasumi.Buried.Moment.Sparse.divide
#print axioms Kasumi.Buried.Moment.Sparse.pole_sign
