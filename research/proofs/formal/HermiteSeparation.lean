import HermiteForm

noncomputable section
namespace Kasumi.Buried.Hermite
open Finset
open scoped ComplexConjugate
variable {N : ℕ} {v : ℕ → ℝ} {xs : List ℂ}

theorem terms_nonnegative (f : ℂ → ℝ) (h : ∀ z ∈ xs, 0 ≤ f z) :
    0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    exact add_nonneg (h _ List.mem_cons_self) (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem terms_nonpositive (f : ℂ → ℝ) (h : ∀ z ∈ xs, f z ≤ 0) :
    (xs.map f).sum ≤ 0 := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    exact add_nonpos (h _ List.mem_cons_self) (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem term_le (f : ℂ → ℝ) (h : ∀ z ∈ xs, f z ≤ 0) {p : ℂ} (hp : p ∈ xs) :
    (xs.map f).sum ≤ f p := by
  induction xs with
  | nil => simp at hp
  | cons z xs ih =>
    have ht := fun q hq => h q (List.mem_cons_of_mem z hq)
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hp with rfl|hp
    · exact add_le_of_nonpos_right (terms_nonpositive f ht)
    exact (add_le_of_nonpos_left (h _ List.mem_cons_self)).trans (ih ht hp)

variable (hn : 0 < N) (hx : xs.length=N) (he : ∀ j, coef xs j = (v j : ℂ))
include hn hx he

theorem real_nodes (hc : ∀ z ∈ xs, conj z ∈ xs) (h : Positive N v 1 0) :
    ∀ z ∈ xs, conj z = z := by
  obtain ⟨u,hu⟩ := at_nodes N hn hx (fun z => ↑z.im)
  have ht (z : ℂ) (hz : z ∈ xs) : term N u 1 0 z = -(z.im^2) := by
    rw [term,hu _ hz,hu _ (hc _ hz)]
    simp [weight,pow_two]
  have hf := h u
  rw [energy_roots _ _ _ _ hx he] at hf
  intro z hz
  have hm := hf.trans (term_le (term N u 1 0) (fun p hp => by rw [ht p hp]; nlinarith) hz)
  rw [ht z hz] at hm
  exact Complex.conj_eq_iff_im.mpr (by nlinarith)

theorem locations (hc : ∀ z ∈ xs, conj z=z) {x y : ℝ} (h : Positive N v x y) :
    ∀ z ∈ xs, 0 ≤ x+y*z.re := by
  classical
  intro z hz
  obtain ⟨u,hu⟩ := at_nodes N hn hx (fun p => if p=z then 1 else 0)
  have ht (p : ℂ) (hp : p ∈ xs) : term N u x y p = if p=z then x+y*z.re else 0 := by
    rw [term,hc _ hp,hu _ hp]
    by_cases h' : p=z
    · simp [weight,h']
    simp [h']
  by_contra! h₀
  have hf := h u
  rw [energy_roots _ _ _ _ hx he] at hf
  have hm := hf.trans (term_le (term N u x y) (fun p hp => by rw [ht p hp]; split_ifs <;> linarith) hz)
  rw [ht z hz,if_pos rfl] at hm
  exact (not_le_of_gt h₀) hm

omit hn in
theorem positive_of_bounds (hc : ∀ z ∈ xs, conj z = z) {x y : ℝ}
    (h : ∀ z ∈ xs, 0 ≤ x+y*z.re) : Positive N v x y := by
  intro u
  rw [energy_roots _ _ _ _ hx he]
  refine terms_nonnegative _ fun z hz => ?_
  rw [term,hc _ hz,Complex.mul_conj,weight]
  simpa using mul_nonneg (Complex.normSq_nonneg (atPoint N u z)) (h z hz)

end Kasumi.Buried.Hermite
#print axioms Kasumi.Buried.Hermite.terms_nonnegative
#print axioms Kasumi.Buried.Hermite.terms_nonpositive
#print axioms Kasumi.Buried.Hermite.term_le
#print axioms Kasumi.Buried.Hermite.real_nodes
#print axioms Kasumi.Buried.Hermite.locations
#print axioms Kasumi.Buried.Hermite.positive_of_bounds
