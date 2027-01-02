import medium_fb_geo

/-! A weighted mass bound per unit azimuth and unit axial length.
The subset estimate only needs hypotheses on the selected cells. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback

variable {n : ℕ}

theorem core_bound_on {q k m : Fin (n+1) → ℝ} {c : ℝ}
    (s : Finset (Fin (n+1))) (hc : 0 ≤ c) (hv : ∀ i ∈ s, 0 < jump q i)
    (hk : ∀ i ∈ s, c * (m i)^2 ≤ k i) :
    c * (∑ i ∈ s, m i)^2 ≤
      (∑ i ∈ s, k i / (jump q i / 2)) * (∑ i ∈ s, jump q i / 2) := by
  let v i := jump q i / 2
  have hp : ∀ i ∈ s, 0 < v i := fun i hi => half_pos (hv i hi)
  have hcs : (∑ i ∈ s, m i)^2 ≤ (∑ i ∈ s, (m i)^2 / v i) * (∑ i ∈ s, v i) :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s
      (fun i hi => div_nonneg (sq_nonneg _) (hp i hi).le)
      (fun i hi => (hp i hi).le)
      (fun i hi => (div_mul_cancel₀ _ (hp i hi).ne').symm)
  refine (mul_le_mul_of_nonneg_left hcs hc).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i hi => (hp i hi).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i hi
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hk i hi) (hp i hi).le

theorem core_bound {q k m : Fin (n+1) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hv : ∀ i, 0 < jump q i) (hk : ∀ i, c * (m i)^2 ≤ k i) :
    c * (∑ i, m i)^2 ≤ (∑ i, k i / (jump q i / 2)) * (q (Fin.last n) / 2) := by
  simpa only [← Finset.sum_div, telescope] using
    core_bound_on (q:=q) (k:=k) (m:=m) Finset.univ hc (fun i _ => hv i) (fun i _ => hk i)

end Kasumi.FreeBoundary.Medium.Annulus.Feedback
end

#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.core_bound_on
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.core_bound
