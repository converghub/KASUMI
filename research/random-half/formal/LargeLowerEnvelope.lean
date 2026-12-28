import LargeLowerIncrement
import LargeLowerPartition

/-! Re-expand a nonconstant opposite pair around a pair with zero weights. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset
namespace Potential
open Tilt Real
variable {I : Type} [DecidableEq I] {σ : I → I} {i j : I} {f g : I → ℝ}

def energy (U : Finset I) (f : I → ℝ) := ∑ k ∈ U, Tilt.price (f k/2)

omit [DecidableEq I] in
theorem energy_pos (U : Finset I) (f : I → ℝ) : 0 ≤ energy U f :=
  sum_nonneg fun _ _ => price_pos _

omit [DecidableEq I] in
theorem zero (U : Finset I) (f : I → ℝ) : Z U 0 f = 1 := by
  simp [Z,mass,wt]

theorem pair_diff (U : Finset I) (hi : i ∉ U) (hj : j ∉ U) (hij : i ≠ j)
    (k : ℕ) (hs : f j = -f i) (he : ∀ x ∈ U, g x = f x) (hg : g i = 0) (hg' : g j = 0) :
    Z (insert i (insert j U)) (k+1) f =
      Z (insert i (insert j U)) (k+1) g + excess (f i)*Z U k f := by
  have hx : i ∉ insert j U := by simp [hi,hij]
  rw [add _ hx,add _ hx,add _ hj,add _ hj,hs,hg,hg',exp_zero,
    vanish _ (k+1) he,vanish _ k he,excess]
  cases k with
  | zero => rw [zero,zero,zero]; ring
  | succ k =>
    rw [add U hj,add U hj,hs,hg',exp_zero,vanish _ (k+1) he,vanish _ k he]
    rw [show exp (f i) * (Z U (k+1) f + exp (-f i) * Z U k f) =
        exp (f i) * Z U (k+1) f + Z U k f by
      rw [mul_add,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]]
    ring

theorem reduce (U : Finset I) (hi : i ∉ U) (hj : j ∉ U) (hij : i ≠ j)
    (k : ℕ) (hs : f j = -f i) (he : ∀ x ∈ U, g x = f x) (hg : g i = 0) (hg' : g j = 0)
    (h1 : Z U k f ≤ U.card.choose k * cap U.card (energy U f))
    (h2 : Z (insert i (insert j U)) (k+1) g ≤
      (insert i (insert j U)).card.choose (k+1)*cap (insert i (insert j U)).card
        (energy (insert i (insert j U)) g)) :
    Z (insert i (insert j U)) (k+1) f ≤
      (insert i (insert j U)).card.choose (k+1)*cap (insert i (insert j U)).card
        (energy (insert i (insert j U)) f) := by
  have hx : i ∉ insert j U := by simp [hi,hij]
  have hv : energy U g = energy U f := sum_congr rfl fun x h => by rw [he x h]
  have ha : energy (insert i (insert j U)) g = energy U f := by
    rw [energy,sum_insert hx,sum_insert hj,hg,hg',zero_div,price_zero,zero_add,zero_add]
    exact hv
  have hb : energy (insert i (insert j U)) f = energy U f + 2*Tilt.price (f i/2) := by
    rw [energy,sum_insert hx,sum_insert hj,hs,neg_div,price_neg,energy]
    ring
  rw [pair_diff U hi hj hij k hs he hg hg',card_insert_of_not_mem hx,card_insert_of_not_mem hj,hb]
  rw [card_insert_of_not_mem hx,card_insert_of_not_mem hj,ha] at h2
  exact (add_le_add h2 (mul_le_mul_of_nonneg_left h1 (excess_pos _))).trans
    (step U.card k (energy_pos U f) (f i))

end Potential

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Potential.reduce
