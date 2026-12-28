import GridLower
import GridUpper
import Minimax

/-! A two-parameter description of every non-dominated budget/error pair.
A corner rectangle has a rows and b columns. Its complement within the
target slab is the set of reads. The unchanged slab is a separate choice. -/
noncomputable section
namespace Kasumi.Grid

variable {n w m k : ℕ} {x y ε D : ℝ}

/-- Holds for *every* downward closed criterion, so count and perimeter
need not have been combined by a linear penalty. -/
theorem rectangle_reduce (hm : 0 < m) (hw : 2*m ≤ w)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (P : ℕ → ℝ → Prop)
    (down : ∀ {d d' : ℕ} {p p' : ℝ}, d' ≤ d → p' ≤ p → P d p → P d' p') :
    (∃ B, P (diff (slab n w m) B).card (cut (mesh n w x y hx hy) B)) ↔
    P 0 (n*x) ∨ ∃ a b : ℕ, a < n ∧ b ≤ m ∧ P (n*m - a*b) (a*x + b*y) := by
  constructor
  · rintro ⟨B,h⟩
    rcases grid_lower hm hw hx hy B with h0 | ⟨a,b,ha,hb,hd,hp⟩
    · exact Or.inl (down (Nat.zero_le _) h0 h)
    · exact Or.inr ⟨a,b,ha,hb,down (Nat.sub_le_iff_le_add.mpr hd) hp h⟩
  · rintro (h | ⟨a,b,ha,hb,h⟩)
    · refine ⟨slab n w m, ?_⟩
      rw [slab_cut hx hy hm (by omega)]
      simpa only [diff, Finset.sdiff_self, Finset.union_empty, Finset.card_empty] using h
    · refine ⟨rect n w a b,down ?_ (rect_cut hx hy ha (by omega)) h⟩
      have hd := rect_diff (w := w) (by omega : m ≤ w) ha.le hb
      omega

def Profile (n m k : ℕ) (x y ε D : ℝ) : Prop :=
  n*x ≤ D ∨ ∃ a b : ℕ, a < n ∧ b ≤ m ∧ n*m - a*b ≤ k ∧
    a*x + b*y + ((n*m - a*b : ℕ) : ℝ)*ε ≤ D

/-- Arbitrary adaptation and arbitrary bounded, spatially dependent
errors are allowed. The bound ε is uniform in this formula. -/
theorem section_iff (hm : 0 < m) (hw : 2*m ≤ w)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ ε) :
    Can (mesh n w x y hx hy) (slab n w m) (fun _ => ε) k D ↔
      Profile n m k x y ε D := by
  rw [can_iff (fun _ => he)]
  simp only [price, Finset.sum_const, nsmul_eq_mul]
  have t := rectangle_reduce (n := n) hm hw hx hy
    (fun d p => d ≤ k ∧ p + (d:ℝ)*ε ≤ D)
    (fun hd hp h => ⟨hd.trans h.1,
      (add_le_add hp (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) he)).trans h.2⟩)
  simpa [Profile] using t

/-- Full access: a sharp noise floor. -/
theorem all_data (hm : 0 < m) (hw : 2*m ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : 0 ≤ ε) (hk : n*m ≤ k) :
    IsLeast {D | Can (mesh n w x y hx hy) (slab n w m) (fun _ => ε) k D}
      (min (n*x) ((n:ℝ)*m*ε)) := by
  constructor
  · apply (section_iff hm hw hx hy he).mpr
    rcases le_total (n*x) ((n:ℝ)*m*ε) with h|h
    · exact Or.inl (min_eq_left h).symm.le
    rw [min_eq_right h]
    by_cases hn : n = 0
    · exact Or.inl (by simp [hn])
    right
    refine ⟨0,0,by omega,Nat.zero_le _,by simpa using hk,?_⟩
    simp
  · intro D hD
    rcases (section_iff hm hw hx hy he).mp hD with h | ⟨a,b,ha,hb,_,h⟩
    · exact (min_le_left _ _).trans h
    have hab := Nat.mul_le_mul ha.le hb
    rw [Nat.cast_sub hab, Nat.cast_mul, Nat.cast_mul] at h
    have hm' : (b:ℝ) ≤ m := Nat.cast_le.mpr hb
    have hn' : (a:ℝ) ≤ n := Nat.cast_le.mpr ha.le
    have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hy
    have h2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) a)
      (mul_nonneg (sub_nonneg.mpr hm') he)
    rcases le_total x ((m:ℝ)*ε) with h3 | h3
    · apply (min_le_left _ _).trans
      have h4 := mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr h3)
      linarith only [h1,h2,h4,h]
    · apply (min_le_right _ _).trans
      have h4 := mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (sub_nonneg.mpr h3)
      linarith only [h1,h2,h4,h]

end Kasumi.Grid
#print axioms Kasumi.Grid.rectangle_reduce
#print axioms Kasumi.Grid.section_iff
#print axioms Kasumi.Grid.all_data
