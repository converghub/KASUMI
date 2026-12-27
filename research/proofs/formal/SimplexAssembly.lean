import SimplexSampling

/-! An entrywise description of the sampled operator. The constant column
is 1. Each other column is formed by its degree diagonal and one downward
shift per coordinate. Applying the sample inverse and then H times the
gradient is exactly the no-through correction for the interpolated data. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {n : ℕ} {p : Scalar I}

def entry (a : Power I) (x : Pt I) :=
  if total a = 0 then 1 else diagonal (Fintype.card I) (total a) * mon a x -
    ∑ i, (a i : ℝ)^2 * mon (lower a i) x

def assembled (c : Index I n → ℝ) (a : Index I n) :=
  ∑ b, c b * entry (powers b) (node a)

def gradient (c : Index I n → ℝ) (x : Pt I) (i : I) :=
  ∑ b, c b * ((powers b i : ℝ) * mon (lower (powers b) i) x)

theorem tri_term (a : Power I) (x : Pt I) : tri (mon a) x = entry a x := by
  by_cases h : total a = 0
  · rw [mon_zeroth a h,tri_const,entry,if_pos h]
  · simp only [tri,mon_origin a h,op_mon,entry,if_neg h,zero_add]

theorem tri_sum {α : Type} (s : Finset α) {p : α → Scalar I}
    (h : ∀ i ∈ s, Poly n (p i)) :
    tri (fun x => ∑ i ∈ s, p i x) = fun x => ∑ i ∈ s, tri (p i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tri_const]
  | @insert a s ha ih =>
    have hs (i) (hi : i ∈ s) := h i (mem_insert_of_mem hi)
    simp only [sum_insert ha]
    rw [tri_add (h a (mem_insert_self _ _)) (poly_sum s hs),ih hs]

theorem assembled_eq (c : Index I n → ℝ) : assembled c = rows c := by
  funext a
  have h (b : Index I n) (_ : b ∈ univ) := (Poly.term _ (powers_deg b)).scale (c b)
  unfold assembled rows expansion
  rw [tri_sum univ (p := fun b x => c b * mon (powers b) x) h]
  exact sum_congr rfl fun b _ => by
    simp only [tri_scale (Poly.term _ (powers_deg b)),tri_term]

theorem gradient_eq (c : Index I n → ℝ) (x : Pt I) (i : I) :
    D i (expansion c) x = gradient c x i := by
  have h (b : Index I n) (_ : b ∈ univ) := (Poly.term _ (powers_deg b)).scale (c b)
  unfold expansion gradient
  rw [D_sum univ (p := fun b x => c b * mon (powers b) x) h]
  exact sum_congr rfl fun b _ => by
    simp only [D_scale (Poly.term _ (powers_deg b)),D_mon]

theorem assembled_result (hn : n ≠ 0) (f : Index I n → ℝ) :
    ∃! c, assembled c = f := by
  obtain ⟨c,h⟩ := (rows_bijective hn).2 f
  refine ⟨c,(assembled_eq c).trans h,fun d hd => ?_⟩
  exact (rows_bijective hn).1 ((assembled_eq d).symm.trans (hd.trans h.symm))

theorem assembled_bubble (c : Index I n → ℝ) :
    (fun i x => H x (gradient c x) i) = bubble (expansion c) := by
  funext i x
  simp only [bubble,gradient_eq]

theorem assembled_lift (hn : n ≠ 0) (hp : Poly n p) (c : Index I n → ℝ)
    (he : ∀ a, assembled c a = p (node a)) (x : Pt I) :
    p x + divergence (fun i y => H y (gradient c y) i) x = avg p := by
  rw [assembled_bubble,rows_solution hn hp c (by rw [← assembled_eq]; exact he)]
  exact bubble_remains hp x

end Kasumi.Simplex

#print axioms Kasumi.Simplex.tri_term
#print axioms Kasumi.Simplex.tri_sum
#print axioms Kasumi.Simplex.assembled_eq
#print axioms Kasumi.Simplex.gradient_eq
#print axioms Kasumi.Simplex.assembled_result
#print axioms Kasumi.Simplex.assembled_bubble
#print axioms Kasumi.Simplex.assembled_lift
