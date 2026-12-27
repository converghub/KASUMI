import FiniteWidthMirror

/-! The signs of barycentric interpolation weights at increasing sites. Used to prove rigidity, including ties. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

variable {f : ℕ → ℝ}

def Rising (n : ℕ) (f : ℕ → ℝ) := ∀ i j, i<j → j≤n → f i<f j
def weight (n : ℕ) (f : ℕ → ℝ) := Lagrange.nodalWeight (Finset.range (n+1)) f

theorem unique_sites (h : Rising n f) : InjOn f ↑(Finset.range (n+1)) := by
  intro i hi j hj he
  have hi₁ : i≤n := Nat.le_of_lt_succ (mem_range.mp hi)
  have hj₁ : j≤n := Nat.le_of_lt_succ (mem_range.mp hj)
  rcases lt_trichotomy i j with hl|hl|hl
  · exact ((h _ _ hl hj₁).ne he).elim
  · exact hl
  exact ((h _ _ hl hi₁).ne he.symm).elim

theorem weight_last (h : Rising n f) : 0<weight n f n := by
  unfold weight Lagrange.nodalWeight
  rw [Finset.range_add_one,Finset.erase_insert (by simp)]
  apply Finset.prod_pos
  intro i hi
  exact _root_.inv_pos.mpr (sub_pos.mpr (h _ _ (mem_range.mp hi) le_rfl))

theorem weight_add (hi : i≤n) (f : ℕ → ℝ) :
    weight (n+1) f i=(f (n+1)-f i)⁻¹ * (-weight n f i) := by
  unfold weight Lagrange.nodalWeight
  rw [Finset.range_add_one,Finset.erase_insert_of_ne (by omega),Finset.prod_insert (by simp)]
  rw [←neg_sub (f (n+1)),inv_neg]
  ring

theorem weight_signed (h : Rising n f) (hi : i≤n) : 0<sign n*sign i*weight n f i := by
  induction n with
  | zero =>
    have h₀ := Nat.eq_zero_of_le_zero hi
    rw [h₀,sign_pair,one_mul]
    exact weight_last h
  | succ n ih =>
    rcases hi.eq_or_lt with he|he
    · rw [he,sign_pair,one_mul];exact weight_last h
    have hu : 0<(f (n+1)-f i)⁻¹ := _root_.inv_pos.mpr (sub_pos.mpr (h _ _ he le_rfl))
    have hv := mul_pos hu (ih (fun i j h₁ h₂ => h _ _ h₁ (h₂.trans (Nat.le_succ _)))
      (Nat.le_of_lt_succ he))
    rw [weight_add (Nat.le_of_lt_succ he),sign_next]
    linarith only [hv]

theorem width_small (h : p.natDegree≤n) :
    p.degree<↑(Finset.range (n+1)).card := by
  rw [Finset.card_range]
  exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le h))

theorem leading_basis (hi : i∈Finset.range (n+1)) (f : ℕ → ℝ) :
    (Lagrange.basis (Finset.range (n+1)) f i).coeff n=weight n f i := by
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi,←Lagrange.nodal_erase_eq_nodal_div hi,coeff_C_mul]
  have he : (Lagrange.nodal ((Finset.range (n+1)).erase i) f).natDegree=n := by
    rw [Lagrange.natDegree_nodal,Finset.card_erase_of_mem hi,Finset.card_range,Nat.add_sub_cancel]
  conv_lhs => rhs;arg 2;rw [←he]
  rw [coeff_natDegree,Lagrange.nodal_monic.leadingCoeff,mul_one];rfl

theorem top_by_sites (h : Rising n f) (hp : p.natDegree≤n) :
    p.coeff n=∑ i∈Finset.range (n+1), p.eval (f i)*weight n f i := by
  conv_lhs => rw [Lagrange.eq_interpolate (unique_sites h) (width_small hp),
    Lagrange.interpolate_apply,finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  rw [coeff_C_mul,leading_basis hi]

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.unique_sites
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.weight_last
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.weight_add
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.weight_signed
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.width_small
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.leading_basis
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.top_by_sites
