import DeepFloorRanks
import ExtraLowerElbows

noncomputable section
namespace Kasumi.Grid.Deep
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]


def deltaWeight (i : Tile) := (3/1000:ℝ)*(i.2.val+1-65/2)

def reflect (i : Tile) : Tile := (i.1, Fin.rev i.2)

theorem anti : Function.Involutive reflect := by
  intro i
  simp [reflect]

theorem reverse_weight (i : Tile) : deltaWeight (reflect i) = -deltaWeight i := by
  have h := i.2.isLt
  simp only [deltaWeight,reflect,Fin.val_rev]
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem price_quad (x : ℝ) : Tilt.price (x/2) ≤ x^2/8 := by
  unfold Tilt.price
  rw [div_le_iff₀ (by positivity)]
  linarith only [show 0 ≤ x^4 by positivity]

theorem energy_le : Potential.energy univ deltaWeight ≤ 314496/100000 := by
  refine (sum_le_sum fun i _ => price_quad (deltaWeight i)).trans ?_
  simp only [deltaWeight,mul_pow,← sum_div,← mul_sum]
  rw [profile_sum (fun j => ((j:ℝ)+1-65/2)^2),profile_second]
  norm_num

theorem one_tail (p : ℕ) {g : Tile → ℝ} (hg : ∀ i, g (reflect i) = -g i)
    (he : Potential.energy univ g ≤ 314496/100000) :
    mass univ p (fun A => exp ((∑ i ∈ A, g i)-41/5)) ≤
      (Fintype.card Tile).choose p * (13/2000:ℝ) := by
  have hn : 5000 ≤ Fintype.card Tile := by norm_num [Tile,Label,Cell]
  have hm := Potential.moment anti hg hn (by linarith only [he]) p
  have hh : exp (-((505:ℝ)/100)) ≤ 13/2000 := by
    apply Seal.exp_upper <;> norm_num [Seal.partialExp,sum_range_succ,Nat.factorial]
  simp only [mass,sub_eq_add_neg,exp_add,← sum_mul]
  refine (mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans ?_
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact le_trans (exp_le_exp.mpr (by linarith only [he])) hh

end Kasumi.Grid.Deep
#print axioms Kasumi.Grid.Deep.one_tail
