import SimplexBernstein

/-! An integer orientation certificate. It suffices to inspect one
nondecreasing word per distinct multiset of corner choices. The signed
determinant bounds hold throughout the closed reference simplex. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {d p : ℕ}

def label (v : Side (Fin d)) : ℤ :=
  match v with
  | none => 0
  | some i => i.val + (1 : ℤ)

def score (w : Fin p → Side (Fin d)) := ∑ i, (i.val : ℤ) * label (w i)
def Ordered (w : Fin p → Side (Fin d)) := Monotone (fun i => label (w i))

theorem score_swap (w : Fin p → Side (Fin d)) (i j : Fin p) (hne : i ≠ j) :
    score (rearrange w (Equiv.swap i j)) =
      score w + ((j.val : ℤ)-i.val) * (label (w i) - label (w j)) := by
  have he (k : Fin p) :
      (k.val : ℤ) * label (w (Equiv.swap i j k)) =
        k.val * label (w k) +
        (if k = i then i.val * (label (w j) - label (w i)) else 0) +
        (if k = j then j.val * (label (w i) - label (w j)) else 0) := by
    by_cases hi : k = i
    · subst k; simp [hne]; ring
    by_cases hj : k = j
    · subst k; simp [hne.symm]; ring
    · simp [hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]
  simp only [score,rearrange,he,sum_add_distrib]
  simp
  ring

theorem ordered_representative (w : Fin p → Side (Fin d)) : ∃ v ∈ orbitWords w, Ordered v := by
  obtain ⟨v,hv,hm⟩ := (orbitWords w).exists_max_image score ⟨w,mem_orbit w⟩
  refine ⟨v,hv,?_⟩
  intro i j hij
  change label (v i) ≤ label (v j)
  rcases hij.eq_or_lt with he | hl
  · rw [he]
  by_contra! hc
  have h₁ : (i.val : ℤ) < j.val := by exact_mod_cast (show i.val < j.val from hl)
  have h₂ := mul_pos (sub_pos.mpr h₁) (sub_pos.mpr hc)
  have h₃ := hm (rearrange v (Equiv.swap i j))
    (orbit_subset hv (mem_image.mpr ⟨_,mem_univ _,rfl⟩))
  rw [score_swap _ _ _ hl.ne] at h₃
  linarith

structure Oriented (h : Word (Fin d) → ℤ) (σ l u : ℤ) : Prop where
  unit : σ = 1 ∨ σ = -1
  positive : 0 < l
  interval : ∀ w, Ordered w → l ≤ σ * grouped h w ∧ σ * grouped h w ≤ u

variable {h : Word (Fin d) → ℤ} {σ l u : ℤ} {s : ℝ} {x : Pt (Fin d)}

theorem oriented_all (H : Oriented h σ l u) (w : Word (Fin d)) :
    l ≤ σ * grouped h w ∧ σ * grouped h w ≤ u := by
  obtain ⟨v,hv,hs⟩ := ordered_representative w
  rw [← grouped_invariant h hv]
  exact H.interval v hs

def decScale (s : ℝ) (d : ℕ) := s ^ d * fact d

theorem decScale_pos (hs : 0 < s) (d : ℕ) : 0 < decScale s d :=
  mul_pos (pow_pos hs _) (fact_pos d)

theorem certified_integer (H : Oriented h σ l u) (hs : 0 < s) (hx : Inside x)
    {z : ℝ} (hz : z = ∑ w, weight w x * coefficient h s w) :
    (l : ℝ) / decScale s d ≤ σ * z ∧ σ * z ≤ (u : ℝ) / decScale s d := by
  have hv (w : Word (Fin d)) :
      (l : ℝ) / decScale s d ≤ σ * coefficient h s w ∧
        (σ : ℝ) * coefficient h s w ≤ (u : ℝ) / decScale s d := by
    have he := oriented_all H w
    have h₁ : (l : ℝ) ≤ σ * (grouped h w : ℝ) := by exact_mod_cast he.1
    have h₂ : (σ : ℝ) * grouped h w ≤ u := by exact_mod_cast he.2
    rw [coefficient,Fintype.card_fin,← mul_div_assoc]
    exact ⟨div_le_div_of_nonneg_right h₁ (decScale_pos hs d).le,
      div_le_div_of_nonneg_right h₂ (decScale_pos hs d).le⟩
  have he := enclose (g := fun w => (σ : ℝ) * coefficient h s w) hx hv
  rw [hz,mul_sum]
  simpa only [mul_left_comm (weight _ _) (σ : ℝ)] using he

theorem orientation_abs (H : Oriented h σ l u) (hs : 0 < s) (hx : Inside x)
    {z : ℝ} (hz : z = ∑ w, weight w x * coefficient h s w) :
    0 < (σ : ℝ) * z ∧ (σ : ℝ) * z = |z| ∧
    (l : ℝ) / decScale s d ≤ |z| ∧ |z| ≤ (u : ℝ) / decScale s d := by
  obtain ⟨hl,hu⟩ := certified_integer H hs hx hz
  have hpos := lt_of_lt_of_le (div_pos (show 0 < (l : ℝ) by exact_mod_cast H.positive)
    (decScale_pos hs _)) hl
  have he : (σ : ℝ) * z = |z| := by
    rw [← abs_of_pos hpos,abs_mul]
    rcases H.unit with h₁ | h₁ <;> simp [h₁]
  rw [← he]
  exact ⟨hpos,rfl,hl,hu⟩

theorem orientation2 {F : Field Plane} (hF : ∀ a, Poly 2 (F a))
    {J : Corners Plane ℤ} (hs : 0 < s) (hJ : Scaled F J s)
    (H : Oriented (mixed2 J) σ l u) {y : Pt Plane} (hy : Inside y) :
    0 < (σ : ℝ) * det2 F y ∧ (σ : ℝ) * det2 F y = |det2 F y| ∧
    (l : ℝ) / decScale s 2 ≤ |det2 F y| ∧ |det2 F y| ≤ (u : ℝ) / decScale s 2 :=
  orientation_abs H hs hy (det2_integer hF hs hJ y)

theorem orientation3 {F : Field Space} (hF : ∀ a, Poly 2 (F a))
    {J : Corners Space ℤ} (hs : 0 < s) (hJ : Scaled F J s)
    (H : Oriented (mixed3 J) σ l u) {y : Pt Space} (hy : Inside y) :
    0 < (σ : ℝ) * det3 F y ∧ (σ : ℝ) * det3 F y = |det3 F y| ∧
    (l : ℝ) / decScale s 3 ≤ |det3 F y| ∧ |det3 F y| ≤ (u : ℝ) / decScale s 3 :=
  orientation_abs H hs hy (det3_integer hF hs hJ y)

end Kasumi.Simplex

#print axioms Kasumi.Simplex.score_swap
#print axioms Kasumi.Simplex.ordered_representative
#print axioms Kasumi.Simplex.oriented_all
#print axioms Kasumi.Simplex.decScale_pos
#print axioms Kasumi.Simplex.certified_integer
#print axioms Kasumi.Simplex.orientation_abs
#print axioms Kasumi.Simplex.orientation2
#print axioms Kasumi.Simplex.orientation3
