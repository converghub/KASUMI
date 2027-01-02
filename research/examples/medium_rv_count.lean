import medium_rv_many_base
import Mathlib.Algebra.Polynomial.Roots

/-! After removing the common factor t², each parcel contributes a linear
numerator and a positive quadratic denominator. Clearing denominators adds
two degrees per further parcel. Eventual negativity rules out cancellation
of the entire numerator, even for coincident or negative turn times. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels
open Polynomial Filter

theorem part_fraction (s : ℝ) :
    ∃ p q : ℝ[X], p.natDegree ≤ 1 ∧ q.natDegree ≤ 2 ∧
      (∀ t, part s t * q.eval t = t^2 * p.eval t) ∧
      (∀ t, 0 < q.eval t) ∧ (∀ᶠ t in atTop, p.eval t < 0) := by
  refine ⟨C s - C (2/3) * X, 1 + (X - C s)^2, ?_, ?_, ?_, ?_, ?_⟩
  · exact (natDegree_sub_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X.le))
  · have h : (X - C s).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    exact natDegree_add_le_of_degree_le (by simp) (natDegree_pow_le_of_le 2 h)
  · intro t
    simp only [part, eval_add, eval_one, eval_pow, eval_sub, eval_X, eval_C, eval_mul]
    rw [div_mul_cancel₀ _ (by positivity)]
    ring
  · intro t
    rw [eval_add, eval_one, eval_pow]
    positivity
  · filter_upwards [eventually_gt_atTop (3*s/2)] with t ht
    rw [eval_sub, eval_C, eval_mul, eval_C, eval_X]
    linarith

theorem blend_fraction (s : ℝ) (l : List ℝ) :
    ∃ p q : ℝ[X], p.natDegree ≤ 2*l.length + 1 ∧ q.natDegree ≤ 2*(l.length + 1) ∧
      (∀ t, blend (s :: l) t * q.eval t = t^2 * p.eval t) ∧
      (∀ t, 0 < q.eval t) ∧ (∀ᶠ t in atTop, p.eval t < 0) := by
  induction l generalizing s with
  | nil =>
    obtain ⟨p,q,hp,hq,he,hpos,hneg⟩ := part_fraction s
    refine ⟨p,q,hp,hq,?_,hpos,hneg⟩
    intro t
    simpa [blend] using he t
  | cons a l ih =>
    obtain ⟨p,q,hp,hq,he,hpos,hneg⟩ := part_fraction s
    obtain ⟨r,d,hr,hd,hf,hdpos,hrneg⟩ := ih a
    refine ⟨p*d + r*q, q*d, ?_, ?_, ?_, ?_, ?_⟩
    · apply natDegree_add_le_of_degree_le
      · exact (natDegree_mul_le_of_le hp hd).trans (by simp only [List.length_cons]; omega)
      · exact (natDegree_mul_le_of_le hr hq).trans (by simp only [List.length_cons]; omega)
    · exact (natDegree_mul_le_of_le hq hd).trans (by simp only [List.length_cons]; omega)
    · intro t
      rw [blend_cons, eval_mul, eval_add, eval_mul, eval_mul]
      linear_combination d.eval t * he t + q.eval t * hf t
    · intro t
      rw [eval_mul]
      exact mul_pos (hpos t) (hdpos t)
    · filter_upwards [hneg, hrneg] with t ht hu
      rw [eval_add, eval_mul, eval_mul]
      exact add_neg (mul_neg_of_neg_of_pos ht (hdpos t)) (mul_neg_of_neg_of_pos hu (hpos t))

/-- Distinct positive zeros, whether crossings or tangencies. The common
zero at the initial time is excluded. -/
theorem blend_upper {l : List ℝ} (hl : l ≠ []) (P : Finset ℝ)
    (hP : ∀ t ∈ P, 0 < t ∧ blend l t = 0) : P.card ≤ 2*l.length-1 := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons s l =>
    obtain ⟨p,q,hp,_,he,_,hneg⟩ := blend_fraction s l
    have hz (t) (ht : t ∈ P) : p.eval t = 0 := by
      obtain ⟨ht',hb⟩ := hP t ht
      apply (mul_eq_zero_iff_left (pow_ne_zero 2 ht'.ne')).mp
      rw [← he, hb, zero_mul]
    by_contra! hc
    have hd : p.natDegree < P.card := by simp only [List.length_cons] at hc; omega
    have h := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p P hz hd
    obtain ⟨t,ht⟩ := hneg.exists
    exact ht.ne (by rw [h, eval_zero])

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.part_fraction
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.blend_fraction
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.blend_upper
