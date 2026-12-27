import FiniteWidthTriangular
import FiniteWidthWeights

/-! A full family of separated real roots determines the polynomial and controls the sign and monotonicity to its left. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

variable {f : ℕ → ℝ}

def Split (p : ℝ[X]) (n : ℕ) (f : ℕ → ℝ) :=
  p.natDegree≤n ∧ (∀ i j, i<j → j<n → f i < f j) ∧ ∀ i, i<n → p.eval (f i)=0

theorem factored (h : Split p n f) :
    p=C (p.coeff n)*Lagrange.nodal (Finset.range n) f := by
  cases n with
  | zero =>
    rw [Finset.range_zero,Lagrange.nodal_empty,mul_one]
    exact eq_C_of_natDegree_le_zero h.1
  | succ n =>
    let Q := Lagrange.nodal (Finset.range (n+1)) f
    have he : Q.natDegree=n+1 := Lagrange.natDegree_nodal.trans (Finset.card_range _)
    have hc : Q.coeff (n+1)=1 := by rw [←he,coeff_natDegree];exact Lagrange.nodal_monic
    have hb : (p-C (p.coeff (n+1))*Q).natDegree≤n := by
      apply lose_top ((natDegree_sub_le ..).trans (max_le h.1
        ((natDegree_C_mul_le ..).trans_eq he)))
      rw [coeff_sub,coeff_C_mul,hc,mul_one,sub_self]
    have hu := unique_sites (n:=n) (f:=f) (fun i j h₁ h₂ => h.2.1 i j h₁ (Nat.lt_succ_of_le h₂))
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero _ hu (width_small hb)
    intro i hi
    rw [eval_sub,eval_mul,h.2.2 _ (mem_range.mp hi),Lagrange.eval_nodal_at_node hi,
      mul_zero,sub_zero]

theorem factor_eval (h : Split p n f) (x : ℝ) :
    p.eval x = p.coeff n * ∏ i∈Finset.range n, (x-f i) := by
  conv_lhs => rw [factored h,eval_mul,eval_C,Lagrange.eval_nodal]

theorem reversed_product (h : Split p n f) (x : ℝ) :
    p.eval x = sign n*p.coeff n * ∏ i∈Finset.range n, (f i-x) := by
  rw [factor_eval h]
  have he : ∀ i, x-f i=(-1:ℝ)*(f i-x) := by intro i;ring
  simp only [he,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,sign]
  ring

theorem no_others (h : Split p n f) (hc : p.coeff n≠0) (hx : p.eval x=0) :
    ∃ i, i<n ∧ f i=x := by
  rw [factor_eval h,mul_eq_zero,or_iff_right hc,Finset.prod_eq_zero_iff] at hx
  obtain ⟨i,hi,hx⟩ := hx
  exact ⟨i,mem_range.mp hi,(sub_eq_zero.mp hx).symm⟩

theorem negative_left (h : Split p n f) (hc : sign n*p.coeff n<0)
    (hx : ∀ i, i<n → x<f i) : p.eval x<0 := by
  rw [reversed_product h]
  exact mul_neg_of_neg_of_pos hc (Finset.prod_pos (fun i hi => sub_pos.mpr (hx _ (mem_range.mp hi))))

theorem rising_left (h : Split p n f) (hc : sign n*p.coeff n<0)
    (hy : ∀ i, i<n → y<f i) (hx : x≤y) : p.eval x≤p.eval y := by
  rw [reversed_product h,reversed_product h]
  exact mul_le_mul_of_nonpos_left
    (Finset.prod_le_prod (fun i hi => (sub_pos.mpr (hy _ (mem_range.mp hi))).le)
      (fun i _ => sub_le_sub_left hx _)) hc.le

theorem rising_strict (h : Split p n f) (hc : sign n*p.coeff n<0) (hn : 1≤n)
    (hy : ∀ i, i<n → y<f i) (hx : x<y) : p.eval x<p.eval y := by
  rw [reversed_product h,reversed_product h]
  exact mul_lt_mul_of_neg_left
    (Finset.prod_lt_prod_of_nonempty (fun i hi => sub_pos.mpr (hy _ (mem_range.mp hi)))
      (fun i _ => sub_lt_sub_left hx _) ⟨0,mem_range.mpr hn⟩) hc

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.factored
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.factor_eval
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.reversed_product
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.no_others
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.negative_left
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.rising_left
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.rising_strict
