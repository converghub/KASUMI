import BuriedNewton

/-! Sign variation with zero coefficients suppressed. Inserting a value never lowers the count. -/
namespace Kasumi.RawRank
variable {s t x y z q : ℝ} {A B : List ℝ} {n k : ℕ}

def jump {F : Type} [Zero F] [LinearOrder F] (s x : F) : ℕ :=
  if s<0 ∧ 0<x ∨ x<0 ∧ 0<s then 1 else 0

def changes {F : Type} [Zero F] [LinearOrder F] (s : F) : List F → ℕ
  | [] => 0
  | x::A => if x=0 then changes s A else jump s x+changes x A

theorem skip (s : ℝ) (A : List ℝ) : changes s (0::A)=changes s A := by simp [changes]

theorem take (s : ℝ) (hx : x≠0) (A : List ℝ) :
    changes s (x::A)=jump s x+changes x A := by simp [changes,hx]

theorem first (A : List ℝ) : changes (0:ℝ) (x::A)=changes x A := by
  by_cases hx : x=0
  · simp [hx,changes]
  simp [changes,hx,jump]

theorem price (s x : ℝ) : jump s x≤1 := by unfold jump; split <;> decide

theorem triangle (s y : ℝ) (hx : x≠0) : jump s y≤jump s x+jump x y := by
  unfold jump
  split_ifs <;> try omega
  rename_i h h₁ h₂
  exfalso
  rcases lt_or_gt_of_ne hx with hx|hx <;> rcases h with h|h
  · exact h₂ (Or.inl ⟨hx,h.2⟩)
  · exact h₁ (Or.inr ⟨hx,h.2⟩)
  · exact h₁ (Or.inl ⟨h.1,hx⟩)
  exact h₂ (Or.inr ⟨h.1,hx⟩)

theorem insert (s x : ℝ) (A : List ℝ) : changes s A≤changes s (x::A) := by
  by_cases hx : x=0
  · simp [hx,skip]
  rw [take s hx]
  induction A with
  | nil => simp [changes]
  | cons y A ih =>
    by_cases hy : y=0
    · simpa [hy,skip] using ih
    rw [take s hy,take x hy]
    have := triangle s y hx
    omega

theorem same (h : (x<0 ∧ y<0) ∨ (0<x ∧ 0<y)) (s : ℝ) (A : List ℝ) :
    changes s (x::A)=changes s (y::A) := by
  have hv : ∀ t, jump t x=jump t y ∧ jump x t=jump y t := by
    intro t
    unfold jump
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [h₁,h₂,not_lt.mpr h₁.le,not_lt.mpr h₂.le]
  rw [take s (by rcases h with h|h; exact h.1.ne; exact h.1.ne' : x≠0),take s (by rcases h with h|h; exact h.2.ne; exact h.2.ne' : y≠0),(hv s).1]
  congr 1
  induction A with
  | nil => rfl
  | cons z A ih => simp [changes,ih,(hv z).2]

theorem cast (s : ℚ) (A : List ℚ) :
    changes (s:ℝ) (A.map (fun x : ℚ => (x:ℝ)))=changes s A := by
  induction A generalizing s with
  | nil => rfl
  | cons x A ih => simp [changes,jump,ih]

end Kasumi.RawRank
#print axioms Kasumi.RawRank.skip
#print axioms Kasumi.RawRank.take
#print axioms Kasumi.RawRank.first
#print axioms Kasumi.RawRank.price
#print axioms Kasumi.RawRank.triangle
#print axioms Kasumi.RawRank.insert
#print axioms Kasumi.RawRank.same
#print axioms Kasumi.RawRank.cast
