import medium_fb_sample
import medium_fb_global
import medium_fb_integrals

/-! Accumulated bulk heating is controlled by entropy production and
the final excess energy. Only the excess bound needs the full path. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback
open Set Driven

variable {n : ℕ} (S : Model n) {z : Phase n} {x : ℝ → Phase n} {T B t : ℝ}

/-- The excess simultaneously bounds the reciprocal cell volumes and
the sum of the entropy increments for equal reference volumes. -/
theorem entropy_gain_cap (hz : z ∈ admissible n) (hk : ∀ i, K (seed n) i ≤ K z i)
    (hB : 0 ≤ B) (he : excess S (V (seed n)) z ≤ B) :
    (∀ i, (vseed n 0)^2 ≤ (B + 2*vseed n 0) * V z i) ∧
    (∑ i, (K z i - K (seed n) i)) ≤ (B + 2*vseed n 0) * excess S (V (seed n)) z := by
  let g i := internal z i + V z i - 2 * V (seed n) i
  -- The gap between these two quantities is the squared volume displacement.
  have hd (i) : K z i - K (seed n) i ≤ g i * V z i := by
    unfold g internal
    rw [seed_k, sub_mul, add_mul, div_mul_cancel₀ _ (hz i).1.ne']
    linarith only [sq_nonneg (V z i - V (seed n) i)]
  have hg (i) : 0 ≤ g i :=
    nonneg_of_mul_nonneg_left ((sub_nonneg.mpr (hk i)).trans (hd i)) (hz i).1
  have hs : (∑ i, g i) ≤ excess S (V (seed n)) z := by
    have hv : (∑ i, V z i) = q z / 2 := by simp only [V, ← Finset.sum_div, telescope, q]
    have hkin : 0 ≤ ∑ i, kinetic S z i := Finset.sum_nonneg fun i _ =>
      div_nonneg (mul_nonneg (m_nonneg S i) (sq_nonneg _)) (mul_nonneg zero_le_two (q_pos hz i).le)
    have hsh : 0 ≤ shellStore S.d (q z) (h z) :=
      le_trans (div_nonneg (mul_nonneg (mass_pos S hz).le (sq_nonneg _)) zero_le_two)
        (shell_positive S.good (show 0 < q z from q_pos hz _) (h z)).1
    unfold g excess energy inside
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hv]
    linarith only [hkin,hsh]
  have hc (i) : internal z i + V z i ≤ B + 2*vseed n 0 := by
    have hi : g i ≤ B :=
      (Finset.single_le_sum (f := g) (fun j _ => hg j) (Finset.mem_univ i)).trans (hs.trans he)
    unfold g at hi
    rw [seed_v] at hi
    exact sub_le_iff_le_add.mp hi
  constructor
  · intro i
    exact (hk i).trans ((div_le_iff₀ (hz i).1).mp
      ((le_add_of_nonneg_right (hz i).1.le).trans (hc i)))
  have hv : 0 < vseed n 0 := by unfold vseed; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (show 0 ≤ B + 2*vseed n 0 by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (hd i).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left (div_nonneg (hz i).2.le (hz i).1.le)).trans (hc i)) (hg i)

/-- A comparison with a primitive of the bulk dissipation. -/
theorem bulk_primitive_cap (hx : Path (flow S) (admissible n) (seed n) T x)
    (hB : 0 ≤ B) (he : ∀ r ∈ Icc 0 T, excess S (V (seed n)) (x r) ≤ B)
    {w : ℝ → ℝ} (hw₀ : w 0 = 0)
    (hw : ∀ r ∈ Icc 0 T, HasDerivAt w (heatBulk S (x r)) r) (ht : t ∈ Icc 0 T) :
    w t ≤ ((B + 2*vseed n 0) / vseed n 0)^2 * excess S (V (seed n)) (x t) := by
  let v := vseed n 0
  let C := B + 2*v
  let gain r := ∑ i, (K (x r) i - K (seed n) i)
  have hv : 0 < v := by unfold v vseed; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hb (r) (hr : r ∈ Icc 0 T) :=
    entropy_gain_cap S (hx.2 r hr).1 (entropy S hx hr) hB (he r hr)
  have hd (r) (hr : r ∈ Icc 0 T) :
      HasDerivAt (fun s => v^2 * w s - C * gain s)
        (v^2 * heatBulk S (x r) - C * ∑ i, S.κ i * D (x r) i ^ 2) r := by
    have hu := HasDerivAt.sum (u := Finset.univ) (A := fun i s => K (x s) i - K (seed n) i)
      (fun i _ => (K_rate S (hx.2 r hr).2 i).sub_const (K (seed n) i))
    exact ((hw r hr).const_mul _).sub (hu.const_mul _)
  have hm : AntitoneOn (fun s => v^2 * w s - C * gain s) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hd r (interior_subset hr)).hasDerivWithinAt) ?_
    intro r hr
    have h := interior_subset hr
    rw [sub_nonpos,heatBulk,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i _
    rw [← mul_div_assoc,div_le_iff₀ ((hx.2 r h).1 i).1,mul_right_comm C]
    exact mul_le_mul_of_nonneg_right ((hb r h).1 i) (mul_nonneg (S.bulk i) (sq_nonneg _))
  have hm₀ := hm (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simp only [hw₀, gain, hx.1, sub_self, Finset.sum_const_zero, mul_zero, sub_nonpos] at hm₀
  change w t ≤ (C / v)^2 * _
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hv 2), mul_comm, pow_two C, mul_assoc]
  exact hm₀.trans (mul_le_mul_of_nonneg_left (hb t ht).2 hC)

/-- The bulk heat produced on each prefix is bounded by its terminal
excess with a factor depending on the common seed volume and the path cap. -/
theorem bulk_cap (hx : Path (flow S) (admissible n) (seed n) T x)
    (hB : 0 ≤ B) (he : ∀ r ∈ Icc 0 T, excess S (V (seed n)) (x r) ≤ B)
    (ht : t ∈ Icc 0 T) :
    warmed S x T t ≤ ((B + 2*vseed n 0) / vseed n 0)^2 * excess S (V (seed n)) (x t) :=
  bulk_primitive_cap S hx hB he (warmed_zero S) (fun _ hr => warmed_rate S hx hr) ht

end Kasumi.FreeBoundary.Medium.Annulus.Feedback
end

#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.entropy_gain_cap
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.bulk_primitive_cap
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.bulk_cap
