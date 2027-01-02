import medium_fb_caps

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback
open Set Filter Driven
open scoped Topology NNReal

variable {n : ℕ} {a T t : ℝ} {x : ℝ → Phase n}

def accumulated (S : Model n) (β s : ℝ) (x : ℝ → Phase n) (t : ℝ) (i : Fin 5) :=
  ∫ r in (0:ℝ)..t, five S β s (x r) i

def limits (n : ℕ) (a : ℝ) (t : ℝ) : Fin 5 → ℝ :=
  ![factorBulk n a * reserve a, reserve a, reserve a, reserve a, (3/16)*t]

/-- The slip loss is known exactly. The other four start at zero. -/
def floors (t : ℝ) : Fin 5 → ℝ := ![0,0,0,0,(3/16)*t]

theorem accumulated_bounds (ha : -1 < a) (hT : 1/2 ≤ T)
    (hx : Path (flow (standard n a)) (admissible n) (seed n) T x)
    (ht : t ∈ Icc 0 T) (i : Fin 5) :
    accumulated (standard n a) (3/4) (1/2) x t i ∈ Icc (floors t i) (limits n a t i) := by
  let S := standard n a
  let z := accumulated S (3/4) (1/2) x t
  have hc := caps ha hT hx ht
  have h0 (j : Fin 5) : 0 ≤ z j :=
    intervalIntegral.integral_nonneg ht.1 (fun r hr =>
      five_nonneg S (hx.2 r ⟨hr.1,hr.2.trans ht.2⟩).1 (by norm_num) _ j)
  have hs : z 1 + z 2 + z 3 ≤ reserve a := by
    have hs' : spent S x T t ≤ reserve a :=
      (le_add_of_nonneg_left (store_pos hx ht)).trans hc.budget
    rw [spent_eq S hx ht] at hs'
    exact hs'
  have hg : z 0 ≤ factorBulk n a * reserve a := by
    have he : stored a (x t) ≤ reserve a :=
      (le_add_of_nonneg_right (spent_nonneg S hx ht)).trans hc.budget
    have hr : z 0 = warmed S x T t := (warmed_eq S ht).symm
    exact hr.le.trans (hc.retained.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _)))
  have h4 : z 4 = 3/16*t := by
    change (∫ _ in (0:ℝ)..t, (3/4:ℝ)*(1/2:ℝ)^2) = _
    rw [intervalIntegral.integral_const,smul_eq_mul]
    ring
  change z i ∈ _
  fin_cases i
  · exact ⟨h0 0,hg⟩
  · exact ⟨h0 1,show z 1 ≤ reserve a by linarith only [hs,h0 2,h0 3]⟩
  · exact ⟨h0 2,show z 2 ≤ reserve a by linarith only [hs,h0 1,h0 3]⟩
  · exact ⟨h0 3,show z 3 ≤ reserve a by linarith only [hs,h0 1,h0 2]⟩
  · exact ⟨h4.ge,h4.le⟩

def deviation (lo hi reading : ℝ) := max (reading-lo) (hi-reading)

theorem limit_error {y lo hi : ℝ} (hy : y ∈ Icc lo hi) (r : ℝ) :
    |r-y| ≤ deviation lo hi r := by
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_sub_left hy.1 r).trans (le_max_left _ _),
    (sub_le_sub_right hy.2 r).trans (le_max_right _ _)⟩

/-- Reference-free outer bounds on a candidate radius and five accumulated
heats. The comparison does not assume that the candidates solve an ODE. -/
theorem reading_error (ha : -1 < a) (hT : 1/2 ≤ T)
    (hx : Path (flow (standard n a)) (admissible n) (seed n) T x)
    (ht : t ∈ Icc 0 T) (r : ℝ) (y : Fin 5 → ℝ) :
    |r - Real.sqrt (q (x t))| ≤ deviation (Real.sqrt (lowQ a)) (Real.sqrt (highQ a)) r ∧
    ∀ i, |y i - accumulated (standard n a) (3/4) (1/2) x t i| ≤
      deviation (floors t i) (limits n a t i) (y i) := by
  have hw := (caps ha hT hx ht).wall
  exact ⟨limit_error ⟨Real.sqrt_le_sqrt hw.1,Real.sqrt_le_sqrt hw.2⟩ r,
    fun i => limit_error (accumulated_bounds ha hT hx ht i) _⟩

end Kasumi.FreeBoundary.Medium.Annulus.Feedback
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.accumulated_bounds
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.limit_error
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.reading_error
