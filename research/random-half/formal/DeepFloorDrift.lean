import DeepFloorExchange

noncomputable section
namespace Kasumi.Grid.Deep.Spread
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
variable {I : Type} [DecidableEq I] {U : Finset I} {p : ℕ} {f : I → ℝ}


def step (f : I → ℝ) (w : Move I) := f w.2.1-f w.2.2

def power (f : I → ℝ) (A : Finset I) := ∑ i ∈ A, (f i)^2

def crossPower (f : I → ℝ) (U A : Finset I) :=
  ∑ i ∈ A, ∑ j ∈ U \ A, (f i-f j)^2

theorem negative (hf : amount f U = 0) {A : Finset I} (ha : A ⊆ U) :
    (∑ i ∈ U \ A, f i) = -amount f A := by
  unfold amount at *
  linarith only [sum_sdiff ha (f:=f),hf]

theorem step_sum (hf : amount f U = 0) {A : Finset I} (ha : A ⊆ U) :
    (∑ i ∈ A, ∑ j ∈ U \ A, (f i-f j)) = U.card * amount f A := by
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,negative hf ha,← mul_sum,card_sdiff ha]
  rw [Nat.cast_sub (card_le_card ha),amount]
  ring

theorem drift (hf : amount f U = 0) (p : ℕ) (g : ℝ → ℝ) :
    (∑ w ∈ moves U p, step f w * g (amount f w.1)) =
      U.card * mass U p (fun A => amount f A*g (amount f A)) := by
  rw [count_moves,mass,mass,mul_sum]
  refine sum_congr rfl fun A hA => ?_
  simp only [step,← sum_mul,step_sum hf (mem_powersetCard.mp hA).1,mul_assoc]

theorem exchange (hf : amount f U = 0) (p : ℕ) (g : ℝ → ℝ) :
    (∑ w ∈ moves U p, step f w * (g (amount f w.1)-g (amount f (back w).1))) =
      2 * U.card * mass U p (fun A => amount f A*g (amount f A)) := by
  have he := invert U p (fun w => step f w*g (amount f w.1))
  have hs (w : Move I) : step f (back w) = -step f w := by simp [step,back]
  simp only [hs,neg_mul,sum_neg_distrib] at he
  simp only [mul_sub,sum_sub_distrib]
  linarith only [he, drift hf p g]

theorem power_split (hf : amount f U = 0) {A : Finset I} (ha : A ⊆ U) :
    crossPower f U A =
      (U \ A).card*power f A + A.card*power f (U \ A)+2*(amount f A)^2 := by
  unfold crossPower power
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    negative hf ha]
  simp only [amount,← sum_mul,← mul_sum]
  ring

end Kasumi.Grid.Deep.Spread
#print axioms Kasumi.Grid.Deep.Spread.exchange
#print axioms Kasumi.Grid.Deep.Spread.power_split
