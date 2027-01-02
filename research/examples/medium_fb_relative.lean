import medium_fb_model
import medium_fb_core

/-! Excess energy relative to cells at rest at unit pressure.
The estimates are pointwise in the state and do not require a trajectory. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback

variable {n : ℕ}

def excess (S : Model n) (v₀ : Row n) (z : Phase n) :=
  energy S z + q z / 2 - 2 * ∑ i, v₀ i

theorem displacement_bound (S : Model n) (v₀ : Row n) {z : Phase n}
    (hz : z ∈ admissible n) (hK : ∀ i, v₀ i ^ 2 ≤ K z i) (A : Finset (Fin (n+1))) :
    ((∑ i ∈ A, V z i) - (∑ i ∈ A, v₀ i))^2 ≤ excess S v₀ z * (∑ i ∈ A, V z i) := by
  let g i := (V z i - v₀ i)^2 / V z i
  have hcell (i) : g i ≤ internal z i + V z i - 2 * v₀ i := by
    unfold g internal
    rw [div_le_iff₀ (hz i).1, sub_mul, add_mul, div_mul_cancel₀ _ (hz i).1.ne']
    linarith only [hK i]
  have ht : (∑ i ∈ A, g i) ≤ excess S v₀ z := by
    have ha : (∑ i ∈ A, g i) ≤ ∑ i, g i :=
      Finset.sum_le_univ_sum_of_nonneg fun i => div_nonneg (sq_nonneg _) (hz i).1.le
    refine ha.trans ((Finset.sum_le_sum fun i _ => hcell i).trans ?_)
    have hv : (∑ i, V z i) = q z / 2 := by simp only [V, ← Finset.sum_div, telescope, q]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hv]
    have hk : 0 ≤ ∑ i, kinetic S z i :=
      Finset.sum_nonneg fun i _ => div_nonneg (mul_nonneg (m_nonneg S i) (sq_nonneg _))
        (mul_nonneg (by norm_num) (q_pos hz i).le)
    have hq : 0 < q z := q_pos hz _
    have hs : 0 ≤ shellStore S.d (q z) (h z) :=
      le_trans (div_nonneg (mul_nonneg (S.good.mass hq).le (sq_nonneg _)) (by norm_num))
        (shell_positive S.good hq (h z)).1
    unfold excess energy inside
    linarith only [hk, hs]
  have hb := core_bound_on (q:=Q z) (m:=fun i => V z i - v₀ i)
    (k:=fun i => (V z i - v₀ i)^2) A zero_le_one (fun i _ => jumps hz i)
    (fun i _ => (one_mul _).le)
  rw [one_mul, Finset.sum_sub_distrib] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right ht (Finset.sum_nonneg fun i _ => (hz i).1.le))

theorem radius_bound (S : Model n) (v₀ : Row n) {z : Phase n}
    (hz : z ∈ admissible n) (hK : ∀ i, v₀ i ^ 2 ≤ K z i) (hinit : ∑ i, v₀ i = 1/2) :
    (Real.sqrt (q z) - 1)^2 ≤ 2 * excess S v₀ z := by
  have hd := displacement_bound S v₀ hz hK Finset.univ
  have hv : (∑ i, V z i) = q z / 2 := by simp only [V, ← Finset.sum_div, telescope, q]
  rw [hv, hinit] at hd
  have hq : 0 < q z := q_pos hz _
  have hr : q z ≤ (Real.sqrt (q z) + 1)^2 := by
    linarith only [Real.sq_sqrt hq.le, Real.sqrt_nonneg (q z)]
  apply le_of_mul_le_mul_right _ hq
  calc
    _ ≤ (Real.sqrt (q z) - 1)^2 * (Real.sqrt (q z) + 1)^2 :=
      mul_le_mul_of_nonneg_left hr (sq_nonneg _)
    _ = (q z - 1)^2 := by
      rw [← mul_pow, show (Real.sqrt (q z) - 1) * (Real.sqrt (q z) + 1) =
        Real.sqrt (q z) ^ 2 - 1 by ring, Real.sq_sqrt hq.le]
    _ ≤ _ := by linarith only [hd]

end Kasumi.FreeBoundary.Medium.Annulus.Feedback
end

#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.displacement_bound
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.radius_bound
