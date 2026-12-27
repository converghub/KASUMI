import FiniteWidthExample

/-! Unit-spaced simple real zeros force a sign change of the sum of two nearby translates in each disjoint interval preceding a zero. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

variable {f : ℕ → ℝ} {w : ℝ}

def Mesh (n : ℕ) (f : ℕ → ℝ) := ∀ i j, i<j → j<n → f i+1≤f j

theorem mesh_sides (hm : Mesh n f) (hi : i<n) (hw : 0<w) (hw' : w<1)
    (hj : j<n) (hne : j≠i) : 0<(f i-w-f j)*(f i+w-f j) := by
  rcases lt_or_gt_of_ne hne with h|h
  · have hs := hm _ _ h hi
    exact mul_pos (by linarith only [hw',hs]) (by linarith only [hw,hs])
  have hs := hm _ _ h hj
  exact mul_pos_of_neg_of_neg (by linarith only [hw,hs]) (by linarith only [hw',hs])

theorem mesh_changes (hf : Split q n f) (hc : q.coeff n≠0) (hm : Mesh n f)
    (hi : i<n) (hw : 0<w) (hw' : w<1) : q.eval (f i-w)*q.eval (f i+w)<0 := by
  rw [factor_eval hf,factor_eval hf,mul_mul_mul_comm,←Finset.prod_mul_distrib,
    ←Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hi)]
  refine mul_neg_of_pos_of_neg (mul_self_pos.mpr hc) (mul_neg_of_neg_of_pos ?_ ?_)
  · exact mul_neg_of_neg_of_pos (by linarith only [hw]) (by linarith only [hw])
  apply Finset.prod_pos
  intro j hj
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  exact mesh_sides hm hi hw hw' (mem_range.mp hj) hne

def pair (q : ℝ[X]) (w : ℝ) := q + q.comp (X+C w)

theorem pair_eval (q : ℝ[X]) (x w : ℝ) : (pair q w).eval x = q.eval x + q.eval (x+w) := by
  simp [pair,eval_comp]

theorem pair_d (q : ℝ[X]) (w : ℝ) : derivative (pair q w)=pair (derivative q) w := by
  simp [pair,derivative_comp]

theorem pair_changes (hf : Split q n f) (hc : q.coeff n≠0) (hm : Mesh n f)
    (hi : i<n) (hw : 0<w) (hw' : w<1) :
    (pair q w).eval (f i-w)*(pair q w).eval (f i)<0 := by
  rw [pair_eval,pair_eval,sub_add_cancel,hf.2.2 _ hi,zero_add,add_zero]
  exact mesh_changes hf hc hm hi hw hw'

theorem pair_root (hf : Split q n f) (hc : q.coeff n≠0) (hm : Mesh n f)
    (hi : i<n) (hw : 0<w) (hw' : w<1) :
    ∃ x∈Ioo (f i-w) (f i), (pair q w).eval x=0 := by
  have hl : f i-w≤f i := sub_le_self _ hw.le
  rcases mul_neg_iff.mp (pair_changes hf hc hm hi hw hw') with h|h
  · exact intermediate_value_Ioo' hl (pair q w).continuousOn
      (show (0:ℝ)∈Ioo ((pair q w).eval (f i)) ((pair q w).eval (f i-w)) from h.symm)
  exact intermediate_value_Ioo hl (pair q w).continuousOn
    (show (0:ℝ)∈Ioo ((pair q w).eval (f i-w)) ((pair q w).eval (f i)) from h)

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.mesh_sides
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.mesh_changes
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.pair_eval
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.pair_d
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.pair_changes
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.pair_root
