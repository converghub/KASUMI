import FiniteWidthWeights

/-! Weak alternation forces rigidity at zero leading coefficient and a strict sign outside the nodes for every nonzero polynomial. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

variable {f : ℕ → ℝ}

def Zigzag (n : ℕ) (f : ℕ → ℝ) (p : ℝ[X]) :=
  ∀ i, i≤n → 0≤sign i*p.eval (f i)

theorem alternating_top (h : Rising n f) (hp : p.natDegree≤n) :
    sign n*p.coeff n=
      ∑ i∈Finset.range (n+1),(sign i*p.eval (f i))*(sign n*sign i*weight n f i) := by
  rw [top_by_sites h hp,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (sign i*sign i)*(sign n*(p.eval (f i)*weight n f i)) := by rw [sign_pair,one_mul]
    _ = _ := by ring

theorem alternating_rigid (h : Rising n f) (hp : p.natDegree≤n) (hs : Zigzag n f p)
    (hc : p.coeff n=0) : p=0 := by
  have ht := alternating_top h hp
  rw [hc,mul_zero] at ht
  have hw (i : ℕ) (hi : i∈Finset.range (n+1)) :=
    weight_signed h (Nat.le_of_lt_succ (mem_range.mp hi))
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i hi => mul_nonneg (hs i (Nat.le_of_lt_succ (mem_range.mp hi))) (hw i hi).le)).mp ht.symm
  apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero _ (unique_sites h)
    (width_small hp)
  intro i hi
  have he := Or.resolve_right (mul_eq_zero.mp (hz i hi)) (hw i hi).ne'
  rcases sign_cases i with hh|hh <;> simpa [hh] using he

theorem alternating_active (hp : p.natDegree≤n) (h : Rising n f)
    (hs : Zigzag n f p) (hne : p≠0) :
    ∃ i ∈ Finset.range (n+1), 0<sign i*p.eval (f i) := by
  by_contra! ha
  apply hne
  apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero _ (unique_sites h) (width_small hp)
  intro i hi
  have he := (ha i hi).antisymm (hs i (Nat.le_of_lt_succ (mem_range.mp hi)))
  rcases sign_cases i with hh|hh <;> simpa [hh] using he

theorem signed_nodal (h : Rising n f) (hi : i∈Finset.range (n+1)) (hx : x<f 0) :
    0<sign n*(Lagrange.nodal ((Finset.range (n+1)).erase i) f).eval x := by
  rw [Lagrange.eval_nodal]
  let S := (Finset.range (n+1)).erase i
  have he : S.card=n := by unfold S;rw [Finset.card_erase_of_mem hi,Finset.card_range,Nat.add_sub_cancel]
  have hh : sign n=∏ _j∈S,(-1:ℝ) := by rw [Finset.prod_const,he];rfl
  rw [hh,←Finset.prod_mul_distrib]
  apply Finset.prod_pos
  intro j hj
  have h₁ := Nat.le_of_lt_succ (mem_range.mp (Finset.mem_erase.mp hj).2)
  have hu : x<f j := by
    cases j with
    | zero => exact hx
    | succ j => exact hx.trans (h 0 _ (Nat.succ_pos _) h₁)
  linarith only [hu]

theorem alternating_outside (h : Rising n f) (hp : p.natDegree≤n) (hs : Zigzag n f p)
    (hne : p≠0) (hx : x<f 0) : 0<p.eval x := by
  let S := Finset.range (n+1)
  have h₁ (i : ℕ) (hi : i∈S) : 0<sign i*(Lagrange.basis S f i).eval x := by
    have hw := weight_signed h (Nat.le_of_lt_succ (mem_range.mp hi))
    have ht := mul_pos hw (signed_nodal h hi hx)
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi,←Lagrange.nodal_erase_eq_nodal_div hi,
      eval_mul,eval_C]
    change 0<sign i*(weight n f i*_ )
    calc
      _ < _ := ht
      _ = _ := by
        conv_rhs => rw [←one_mul (sign i),←sign_pair n]
        ring
  have he (i : ℕ) :
      (C (p.eval (f i))*Lagrange.basis S f i).eval x =
       (sign i*p.eval (f i))*(sign i*(Lagrange.basis S f i).eval x) := by
    rw [eval_mul,eval_C]
    conv_lhs => rw [←one_mul (p.eval (f i)),←sign_pair i]
    ring
  conv_rhs => rw [Lagrange.eq_interpolate (unique_sites h) (width_small hp),
    Lagrange.interpolate_apply,eval_finset_sum]
  apply Finset.sum_pos'
  · intro i hi
    rw [he]
    exact mul_nonneg (hs i (Nat.le_of_lt_succ (mem_range.mp hi))) (h₁ i hi).le
  obtain ⟨i,hi,hi'⟩ := alternating_active hp h hs hne
  exact ⟨i,hi,by rw [he];exact mul_pos hi' (h₁ i hi)⟩

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.alternating_top
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.alternating_rigid
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.alternating_active
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.signed_nodal
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.alternating_outside
