import SimplexReaction

/-! Frozen weak reaction in the assembled sign convention. External
terms may be retained on an arbitrary subset of sides. A sufficient
condition for cancellation is a zero test, a zero trial, or a fixed
increment on each such side. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {n k m : ℕ} {α : Type} [Fintype α]

def boundaryWork (R : Rule I k) (B : Finset (Side I)) (v : Field I) (p q : Scalar I) :=
  (∑ f ∈ B, rate R (carry v (fun x => p x * q x)) f) / 2

def reaction (V : Volume I n) (R : Rule I k) (B : Finset (Side I)) (v : Field I)
    (p q : Scalar I) := volumeReaction V v p q - boundaryWork R B v p q

def FixedBoundary (B : Finset (Side I)) (p q : Scalar I) (δ η : Side I → ℝ) :=
  ∀ f ∈ B, ∀ x, Inside x → OnFace f x → (δ f-η f) * (p x * q x) = 0

def physicalAdvection (A : Tensor I) (Z : Scalar I) (u : Field I) (p : Scalar I) (x : Pt I) :=
  ∑ j, u j x * ∑ i, D i p x * (A i j x / Z x)

theorem geometry_cancels {F u : Field I} {A : Tensor I} {Z : Scalar I}
    (g : Geometry F A Z) {x : Pt I} (hz : Z x ≠ 0) (p : Scalar I)
    (δ : Side I → ℝ) (c : Index I m → ℝ) :
    Z x * physicalAdvection A Z (transport F Z u δ c) p x =
      advect (updated (applyMatrix A u) δ c) p x := by
  simp only [advect,← transport_pull g hz u δ c]
  simp only [physicalAdvection,applyMatrix,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  field_simp
  ring

omit [DecidableEq I] in
theorem fixed_on (B : Finset (Side I)) (p q : Scalar I) (δ η : Side I → ℝ)
    (h : ∀ f ∈ B, δ f = η f ∨ (∀ x, Inside x → OnFace f x → p x = 0) ∨
      (∀ x, Inside x → OnFace f x → q x = 0)) :
    FixedBoundary B p q δ η := by
  intro f hf x hx hg
  rcases h f hf with h₀ | h₁ | h₂
  · simp [h₀]
  · simp [h₁ x hx hg]
  · simp [h₂ x hx hg]

theorem exterior_unchanged (R : Rule I k) (B : Finset (Side I)) (v : Field I)
    (c : Index I m → ℝ) (p q : Scalar I) (δ η : Side I → ℝ)
    (hb : FixedBoundary B p q δ η) :
    boundaryWork R B (updated v δ c) p q = boundaryWork R B (updated v η c) p q := by
  unfold boundaryWork
  congr 1
  refine sum_congr rfl fun f hf => ?_
  unfold rate
  congr 1
  apply rule_local
  intro x hx hg
  rw [normal_carry,normal_carry,normal_updated v δ c hg,normal_updated v η c hg]
  linear_combination fact (Fintype.card I-1) * hb f hf x hx hg

theorem frozen_force (V : Volume I n) (hn : 4 ≤ n) (R : Rule I k)
    (B : Finset (Side I)) (s : α → Slot I) (p q : α → ℝ) (v : Field I)
    (c : Index I m → ℝ) (δ η : Side I → ℝ)
    (hb : FixedBoundary B (trial s p) (trial s q) δ η) :
    reaction V R B (updated v δ c) (trial s p) (trial s q) -
    reaction V R B (updated v η c) (trial s p) (trial s q) =
      ∑ f, (δ f-η f) * forceLoad s p q f := by
  unfold reaction
  rw [exterior_unchanged R B v c _ _ δ η hb,sub_sub_sub_cancel_right,
    frozen_volume V hn s p q]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.geometry_cancels
#print axioms Kasumi.Simplex.fixed_on
#print axioms Kasumi.Simplex.exterior_unchanged
#print axioms Kasumi.Simplex.frozen_force
