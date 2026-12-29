import ImpactBlockingPeak

/-! Lift the width decision to three unknowns. A reading is the intersection of two
convex sets. The two strict sensor floors are kept as separate convex sets. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

def half (z : Quadratic.Row) (d : ℝ) : Set (ℝ × Quote) :=
  {x | d < eval z x.1 x.2}

def slice (t τ σ p q d : ℝ) (A : ι → Reading) : ι ⊕ Bool → Set (ℝ × Quote) :=
  Sum.elim (fun i => half (Quadratic.lower t τ σ (A i)) 0 ∩
    half (Quadratic.upper t τ σ (A i)) d) (fun b => half (threshold p q b) 0)

def Meets (t τ σ p q d : ℝ) (A : ι → Reading) (I : Finset ι) (B : Finset Bool) :=
  ∃ x, (∀ i ∈ I, x ∈ slice t τ σ p q d A (.inl i)) ∧
    ∀ b ∈ B, x ∈ slice t τ σ p q d A (.inr b)

theorem convex_half {z : Quadratic.Row} (hk : 0 ≤ z.k) (d : ℝ) :
    Convex ℝ (half z d) := by
  rintro ⟨u,r⟩ (h1 : d < eval z u r) ⟨v,s⟩ (h2 : d < eval z v s) a b ha hb hab
  change d < eval z (a*u+b*v) (a • r + b • s)
  have hid : eval z (a*u+b*v) (a • r + b • s) =
      a*eval z u r+b*eval z v s+z.k/2*a*b*normSq (r-s) := by
    rw [show b = 1-a by linarith]
    simp only [eval,normSq,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [hid]
  have hn := Quadratic.norm_nonneg (r-s)
  apply lt_add_of_lt_of_nonneg _ (by positivity)
  rcases ha.eq_or_lt with h|h
  · rw [← h,show b = 1 by linarith,zero_mul,zero_add,one_mul]
    exact h2
  have hlt := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 h)
    (mul_le_mul_of_nonneg_left h2.le hb)
  rwa [← add_mul,hab,one_mul] at hlt

theorem convex_slice (ht : 0 ≤ t) (τ σ p q d : ℝ) (A : ι → Reading) (i : ι ⊕ Bool) :
    Convex ℝ (slice t τ σ p q d A i) := by
  rcases i with i|(_|_)
  · exact (convex_half (z := Quadratic.lower t τ σ (A i)) ht 0).inter
      (convex_half (z := Quadratic.upper t τ σ (A i)) ht d)
  · exact convex_half (z := threshold p q false) le_rfl 0
  exact convex_half (z := threshold p q true) le_rfl 0

theorem site_iff {d : ℝ} (i : ι) :
    (u,r) ∈ slice t τ σ p q d A (.inl i) ↔
      0 < low t τ σ A r i + u ∧ d < high t τ σ A r i - u := by
  rw [← lower_slack (p := p) (q := q),← upper_slack (p := p) (q := q)]
  rfl

theorem axis_iff {d : ℝ} :
    (∀ b, (u,r) ∈ slice t τ σ p q d A (.inr b)) ↔ p < r.1 ∧ q < r.2 := by
  have hx : (u,r) ∈ slice t τ σ p q d A (.inr false) ↔ p < r.1 := by
    change 0 < eval (threshold p q false) u r ↔ _
    rw [threshold_rows.1,sub_pos]
  have hy : (u,r) ∈ slice t τ σ p q d A (.inr true) ↔ q < r.2 := by
    change 0 < eval (threshold p q true) u r ↔ _
    rw [threshold_rows.2,sub_pos]
  exact ⟨fun h => ⟨hx.mp (h false),hy.mp (h true)⟩,
    fun h b => by cases b; exact hx.mpr h.1; exact hy.mpr h.2⟩

theorem lifted [Finite ι] [Nonempty ι] {d : ℝ} :
    (∃ x, ∀ z, x ∈ slice t τ σ p q d A z) ↔ Strict (width t τ σ p q A) d := by
  constructor
  · rintro ⟨⟨u,r⟩,h⟩
    obtain ⟨i,j,hm⟩ := minima t τ σ A r
    obtain ⟨hx,hy⟩ := axis_iff.mp (fun b => h (.inr b))
    have h1 := ((site_iff i).mp (h (.inl i))).1
    have h2 := ((site_iff j).mp (h (.inl j))).2
    exact ⟨r,(open_width hm).mpr ⟨hx,hy,by linarith⟩⟩
  rintro ⟨r,h⟩
  obtain ⟨i,j,hm⟩ := minima t τ σ A r
  obtain ⟨hx,hy,hz⟩ := (open_width hm).mp h
  refine ⟨((high t τ σ A r j-low t τ σ A r i-d)/2,r),?_⟩
  rintro (k|b)
  · rw [site_iff]
    exact ⟨by linarith [hm.left k],by linarith [hm.right k]⟩
  exact axis_iff.mpr ⟨hx,hy⟩ b

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.convex_half
#print axioms Kasumi.Impact.Envelope.Blocking.convex_slice
#print axioms Kasumi.Impact.Envelope.Blocking.site_iff
#print axioms Kasumi.Impact.Envelope.Blocking.axis_iff
#print axioms Kasumi.Impact.Envelope.Blocking.lifted
