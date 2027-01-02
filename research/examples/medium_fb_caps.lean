import medium_fb_response
import medium_fb_heatcap
import medium_fb_ledger

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback
open Set Filter Driven
open scoped Topology NNReal

variable {n : ℕ} {a T t : ℝ} {x : ℝ → Phase n}

def factorBulk (n : ℕ) (a : ℝ) := ((reserve a + 2*vseed n 0) / vseed n 0)^2

def lowQ (a : ℝ) := min (1+a) (1/(1+a))
def highQ (a : ℝ) := max (1+a) (1/(1+a))

theorem roots {y : ℝ} (ha : -1 < a) (hp : (1+a)*(y-1)^2 ≤ a^2*y) :
    y ∈ Icc (lowQ a) (highQ a) := by
  have h : 0 < 1+a := by linarith
  have hm : (y-(1+a))*(y-1/(1+a)) ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ h
    rw [mul_comm (1+a),mul_assoc,sub_mul y (1/(1+a)),div_mul_cancel₀ _ h.ne']
    linarith only [hp]
  rcases le_total y (1+a) with h1|h1
  · rcases h1.eq_or_lt with he|he
    · exact ⟨(min_le_left _ _).trans he.ge,h1.trans (le_max_left _ _)⟩
    have h2 : 1/(1+a) ≤ y := by
      apply le_of_not_gt
      intro h2
      exact (not_lt.mpr hm) (mul_pos_of_neg_of_neg (sub_neg.mpr he) (sub_neg.mpr h2))
    exact ⟨(min_le_right _ _).trans h2,h1.trans (le_max_left _ _)⟩
  · rcases h1.eq_or_lt with he|he
    · exact ⟨(min_le_left _ _).trans h1,he.ge.trans (le_max_left _ _)⟩
    have h2 : y ≤ 1/(1+a) := by
      apply le_of_not_gt
      intro h2
      exact (not_lt.mpr hm) (mul_pos (sub_pos.mpr he) (sub_pos.mpr h2))
    exact ⟨(min_le_left _ _).trans h1,h2.trans (le_max_right _ _)⟩

theorem store_pos (hx : Path (flow (standard n a)) (admissible n) (seed n) T x)
    (ht : t ∈ Icc 0 T) : 0 ≤ stored a (x t) := by
  have hq : 0 < q (x t) := q_pos (hx.2 t ht).1 _
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left
    ((sq_nonneg _).trans (stored_bound hx ht)) hq) zero_lt_two

structure Caps (a : ℝ) (x : ℝ → Phase n) (T t : ℝ) : Prop where
  wall : q (x t) ∈ Icc (lowQ a) (highQ a)
  budget : stored a (x t) + spent (standard n a) x T t ≤ reserve a
  retained : warmed (standard n a) x T t ≤ factorBulk n a * stored a (x t)
  cells : ∀ A : Finset (Fin (n+1)),
    ((∑ i ∈ A, V (x t) i) - (∑ i ∈ A, vseed n i))^2 ≤
      reserve a * (∑ i ∈ A, V (x t) i)

theorem caps (ha : -1 < a) (hT : 1/2 ≤ T)
    (hx : Path (flow (standard n a)) (admissible n) (seed n) T x)
    (ht : t ∈ Icc 0 T) : Caps a x T t := by
  have hr (r) (hr : r ∈ Icc 0 T) :=
    response ha hT hx (w := spent (standard n a) x T) (spent_zero _)
      (fun _ hu => spent_nonneg _ hx hu) (fun _ hu => spent_rate _ hx hu) hr
  have he (r) (h : r ∈ Icc 0 T) : stored a (x r) ≤ reserve a :=
    (le_add_of_nonneg_right (spent_nonneg _ hx h)).trans (hr r h).1
  have hb : 0 ≤ reserve a := (store_pos hx ht).trans (he t ht)
  refine ⟨roots ha (hr _ ht).2,(hr _ ht).1,bulk_cap _ hx hb he ht,?_⟩
  intro A
  have hd := displacement_bound (standard n a) (V (seed n)) (hx.2 t ht).1
    (fun i => (seed_k n i).symm.le.trans (entropy _ hx ht i)) A
  have hi := hd.trans (mul_le_mul_of_nonneg_right (he t ht)
    (Finset.sum_nonneg (fun i _ => ((hx.2 t ht).1 i).1.le)))
  simpa only [seed_v] using hi

end Kasumi.FreeBoundary.Medium.Annulus.Feedback
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.roots
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.store_pos
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.caps
