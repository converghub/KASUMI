import PressureWorkDivisors

/-! Exact CG over cleared integers. Unit common divisors always work. Larger common divisors do not change termination. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

variable {M L : ℝ} (u : Vec E) (p : Vec V)
  (hM : 0 < M) (hL : 0 < L) (hw : Cleared g M)
  (h0 : IntegralVec (L • residual g u p))
  (a b : ℕ → Encoded V → ℝ)
  (ha : ∀ n e, 0 < a n e) (hb : ∀ n e, 0 < b n e)
  (h₁ : ∀ n e, IntegerCode e → headShares g e M (a n e))
  (h₂ : ∀ n e, IntegralVec (tailNum g e M (a n e)) →
    dividesAll (b n e) (tailNum g e M (a n e)))

include hM hL hw h0
include ha hb h₁ h₂ in
theorem exact_integer_cg (n : ℕ) :
    let e := integerRun g u p a b M L n
    IntegerCode e ∧ 0 < e.den ∧ e.r=rescaled g u p e M L ∧
      (Solves g u (decode p e M L).x ↔ steps g u p ≤ n) := by
  obtain ⟨he,hf,hr⟩ := decoded_run g hM hL u p a b ha hb n
  refine ⟨?_,hf.1,hr,integer_finite g hM hL u p a b ha hb n⟩
  clear he hf hr
  induction n with
  | zero => exact ⟨fun _ => whole_zero,h0,h0,whole_one⟩
  | succ n ih =>
    let e := integerRun g u p a b M L n
    rw [integerRun,stepCode]
    split_ifs
    · exact ih
    exact divided_code g (ha n e) (hb n e) p e u hw h0 ih
      (decoded_run g hM hL u p a b ha hb n).2.2 (h₁ n e ih) (h₂ n e)

theorem unnormalized (n : ℕ) :
    let e := integerRun g u p (fun _ _ => 1) (fun _ _ => 1) M L n
    IntegerCode e ∧ 0 < e.den ∧ e.r=rescaled g u p e M L ∧
      (Solves g u (decode p e M L).x ↔ steps g u p ≤ n) := by
  apply exact_integer_cg g u p hM hL hw h0 _ _ (fun _ _ => one_pos) (fun _ _ => one_pos)
  · intro _ e hi
    obtain ⟨h₁,h₂,_⟩ := undivided g e hw hi
    exact ⟨by_one h₁,vector_by_one h₂⟩
  exact fun _ _ hi => vector_by_one hi

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.exact_integer_cg
#print axioms Kasumi.PressureWork.unnormalized
