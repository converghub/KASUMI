import InteractionBlindParabolas

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}


def gapLeft (l a b c d : ℝ) (j : Fin 3) := ![l,max l (if a ≤ c then b else d),max l (max b d)] j
def gapRight (h a c : ℝ) (j : Fin 3) := ![min h (min a c),min h (max a c),h] j

theorem gap_union {x a b c d : ℝ} :
    (x ≤ a ∨ b ≤ x) ∧ (x ≤ c ∨ d ≤ x) ↔
      x ≤ min a c ∨ ((if a ≤ c then b else d) ≤ x ∧ x ≤ max a c) ∨ max b d ≤ x := by
  split_ifs with h
  · rw [min_eq_left h,max_eq_right h,max_le_iff]
    constructor
    · rintro ⟨h₁|h₁,h₂|h₂⟩
      · exact Or.inl h₁
      · exact Or.inl h₁
      · exact Or.inr (Or.inl ⟨h₁,h₂⟩)
      exact Or.inr (Or.inr ⟨h₁,h₂⟩)
    rintro (hx|⟨h₁,h₂⟩|⟨h₁,h₂⟩)
    · exact ⟨Or.inl hx,Or.inl (hx.trans h)⟩
    · exact ⟨Or.inr h₁,Or.inl h₂⟩
    exact ⟨Or.inr h₁,Or.inr h₂⟩
  have hl := le_of_not_ge h
  rw [min_eq_right hl,max_eq_left hl,max_le_iff]
  constructor
  · rintro ⟨h₁|h₁,h₂|h₂⟩
    · exact Or.inl h₂
    · exact Or.inr (Or.inl ⟨h₂,h₁⟩)
    · exact Or.inl h₂
    exact Or.inr (Or.inr ⟨h₁,h₂⟩)
  rintro (hx|⟨h₁,h₂⟩|⟨h₁,h₂⟩)
  · exact ⟨Or.inl (hx.trans hl),Or.inl hx⟩
  · exact ⟨Or.inl h₂,Or.inr h₁⟩
  exact ⟨Or.inr h₁,Or.inr h₂⟩

theorem gaps_iff {x l h a b c d : ℝ} :
    (∃ j : Fin 3, x ∈ Icc (gapLeft l a b c d j) (gapRight h a c j)) ↔
    x ∈ Icc l h ∧ (x ≤ a ∨ b ≤ x) ∧ (x ≤ c ∨ d ≤ x) := by
  rw [gap_union]
  constructor
  · rintro ⟨j,hj⟩
    fin_cases j <;> simp [gapLeft,gapRight,le_min_iff,max_le_iff] at hj
    · exact ⟨⟨hj.1,hj.2.1⟩,Or.inl (le_min hj.2.2.1 hj.2.2.2)⟩
    · exact ⟨⟨hj.1.1,hj.2.1⟩,Or.inr (Or.inl ⟨hj.1.2,le_max_iff.mpr hj.2.2⟩)⟩
    exact ⟨⟨hj.1.1,hj.2⟩,Or.inr (Or.inr (max_le hj.1.2.1 hj.1.2.2))⟩
  rintro ⟨⟨hx,hy⟩,h₁|⟨h₁,h₂⟩|h₁⟩
  · exact ⟨0,hx,le_min hy h₁⟩
  · exact ⟨1,max_le hx h₁,le_min hy h₂⟩
  exact ⟨2,max_le hx h₁,hy⟩

end Kasumi.Interaction
#print axioms Kasumi.Interaction.gap_union
#print axioms Kasumi.Interaction.gaps_iff
