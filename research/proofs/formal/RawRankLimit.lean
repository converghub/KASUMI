import RawRankRecord

/-! Even an arbitrary single cutoff cannot isolate an interior range of products on a physical fiber. -/
namespace Kasumi.RawRank
open Buried Buried.Hermite PressureScan Condition
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y z q : ℝ}
variable {U V : List ℝ} {m n i : ℕ} {w : ℚ}
open BuriedFV
variable {B : List Span} {rs : List Cut} {r : Summary} {grid : List ℚ} {η R : ℚ}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {J : Span} {S : List Band}

theorem one_sided (A : List ℝ) : Monotone (fun t => changes t A) ∨ Antitone (fun t => changes t A) := by
  induction A with
  | nil => exact Or.inl (fun _ _ _ => le_rfl)
  | cons y A ih =>
    rcases lt_trichotomy y 0 with hy|hy|hy
    · left
      intro x z hx
      simp only [take _ hy.ne,jump,hy,not_lt.mpr hy.le,false_and,and_false,and_true,or_false,true_and,false_or]
      split_ifs <;> first | omega | exfalso; linarith
    · simpa only [hy,skip] using ih
    right
    intro x z hx
    simp only [take _ hy.ne',jump,hy,not_lt.mpr hy.le,false_and,and_false,and_true,or_false,true_and,false_or]
    split_ifs <;> first | omega | exfalso; linarith

variable {T V₁ V₂ : Train a}

theorem single_cut (h₁ : Pinned o V₁ x) (h₂ : Pinned o V₂ y) (h₃ : Pinned o T z)
    (hxy : x≤y) (hyz : y≤z) (r : Cut) (h : Accept V₂.points r) :
    Accept V₁.points r ∨ Accept T.points r := by
  rw [Accept,sign_count h₂] at h
  rw [Accept,Accept,sign_count h₁,sign_count h₃]
  rcases one_sided (reals (signs (fixedPart o) r.level r.right)) with he|he
  · exact Or.inl ((he (add_le_add_right hxy _)).trans h)
  exact Or.inr ((he (add_le_add_right hyz _)).trans h)

end Kasumi.RawRank
#print axioms Kasumi.RawRank.one_sided
#print axioms Kasumi.RawRank.single_cut
